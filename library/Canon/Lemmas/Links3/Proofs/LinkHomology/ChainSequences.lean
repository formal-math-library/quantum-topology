import Canon.Bridge.Proofs.LinkHomology.Refinement
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Quiver.PathSplit
import Canon.Other.Proofs.LinkHomology.Spectrum.DiagramRefinement

/-!
# Chains of morphisms and sequences of composable morphisms

A chain of non-identity morphisms is recorded in some proofs by its objects and all the composites
between them (`Canon.LinkHomology.MorphismChain`); officially it is a sequence of composable
morphisms without identities. When no composite of non-identity morphisms is an identity, every such
sequence belongs to exactly one chain.

## Main results

* `Published3.Links.ChainSequences.chainSeq`: the sequence of a chain.
* `Published3.Links.ChainSequences.exists_chainSeq_eq`: every sequence arises.
* `Published3.Links.ChainSequences.heq_of_chainSeq_eq`: it arises from one chain only.
* `Published3.Links.ChainSequences.chainSeq_eq_comp`: the two parts of a chain.
* `Published3.Links.ChainSequences.chainSeq_removeNth`: the chain without an object.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (MorphismChain IsIdentityMorphism HasNoIdentityComposites)

universe v u

namespace Published3.Links.ChainSequences

variable {C : Type u} [Category.{v} C] {x y z : C} {f : x ⟶ y} {m : ℕ}

/-- The part of a chain after its first intermediate object. -/
def tail (c : MorphismChain f (m + 1)) : MorphismChain (c.below 0) m :=
  c.restrictAfter 0 Fin.succ Fin.strictMono_succ Fin.succ_pos

/-- The sequence of the morphisms of a chain. -/
def chainSeq : ∀ {m : ℕ} {x y : C} {f : x ⟶ y}, MorphismChain f m → Quiver.Path x y
  | 0, _, _, f, _ => f.toPath
  | _ + 1, _, _, _, c => (c.above 0).toPath.comp (chainSeq (tail c))

/-- The composite of the sequence of a chain. -/
theorem composePath_chainSeq : ∀ {m : ℕ} {x y : C} {f : x ⟶ y} (c : MorphismChain f m),
    composePath (chainSeq c) = f
  | 0, _, _, _, _ => composePath_toPath _
  | _ + 1, _, _, _, c => by
    rw [chainSeq, composePath_comp, composePath_toPath, composePath_chainSeq, c.above_below]

/-- The sequence of a chain has one morphism more than the chain has intermediate objects. -/
theorem length_chainSeq : ∀ {m : ℕ} {x y : C} {f : x ⟶ y} (c : MorphismChain f m),
    (chainSeq c).length = m + 1
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, _, c => by
    rw [chainSeq, Quiver.Path.length_comp, length_chainSeq, Quiver.Path.length_toPath, add_comm]

/-- The sequence of a chain has no identity. -/
theorem noIdentity_chainSeq : ∀ {m : ℕ} {x y : C} {f : x ⟶ y} (c : MorphismChain f m),
    NoIdentity (chainSeq c)
  | 0, _, _, _, c => (noIdentity_toPath _).2 fun h e => c.not_isIdentity ⟨h, e⟩
  | _ + 1, _, _, _, c => (noIdentity_comp _ _).2
    ⟨(noIdentity_toPath _).2 fun h e => c.not_isIdentity_above 0 ⟨h, e⟩, noIdentity_chainSeq _⟩

/-- Chains through equal selections of objects have the same sequence. -/
theorem chainSeq_restrict_congr (c : MorphismChain f m) {m' : ℕ} {φ φ' : Fin m' → Fin m}
    (h : φ = φ') (hφ : StrictMono φ) (hφ' : StrictMono φ') :
    chainSeq (c.restrict φ hφ) = chainSeq (c.restrict φ' hφ') := by
  subst h
  rfl

/-- Removing an intermediate object from a chain composes two morphisms of its sequence. -/
theorem exists_chainSeq_removeNth : ∀ {m : ℕ} {x y : C} {f : x ⟶ y} (c : MorphismChain f (m + 1))
    (i : Fin (m + 1)), ∃ (a b d : C) (p : Quiver.Path x a) (g : a ⟶ b) (h : b ⟶ d)
      (q : Quiver.Path d y), chainSeq c = (p.cons g).comp (h.toPath.comp q) ∧ p.length = i ∧
        chainSeq (c.removeNth i) = (p.cons (g ≫ h)).comp q := by
  intro m
  induction m with
  | zero =>
    intro x y f c i
    obtain rfl : i = 0 := Fin.eq_zero i
    refine ⟨_, _, _, .nil, c.above 0, c.below 0, .nil, rfl, rfl, ?_⟩
    show f.toPath = _
    rw [c.above_below]
    rfl
  | succ m ih =>
    intro x y f c i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨_, _, _, .nil, c.above 0, (tail c).above 0, chainSeq (tail (tail c)), rfl, rfl, ?_⟩
      exact congrArg (fun g => (Quiver.Hom.toPath g).comp (chainSeq (tail (tail c))))
        (c.above_between (Fin.succ_pos 0)).symm
    · obtain ⟨a, b, d, p, g, h, q, h₁, h₂, h₃⟩ := ih (tail c) j
      refine ⟨a, b, d, (c.above 0).toPath.comp p, g, h, q, ?_, ?_, ?_⟩
      · rw [chainSeq, h₁, ← Quiver.Path.comp_assoc]
        rfl
      · rw [Quiver.Path.length_comp, h₂, Quiver.Path.length_toPath, add_comm]
        rfl
      · have hφ : j.succ.succAbove = Fin.cases 0 fun l => (j.succAbove l).succ := funext fun l =>
          Fin.cases (Fin.succ_succAbove_zero j) (fun l => Fin.succ_succAbove_succ j l) l
        have hmono : StrictMono (Fin.cases 0 fun l => (j.succAbove l).succ : Fin (m + 1) → _) :=
          hφ ▸ Fin.strictMono_succAbove _
        have key : chainSeq (c.removeNth j.succ) =
            (c.above 0).toPath.comp (chainSeq ((tail c).removeNth j)) :=
          chainSeq_restrict_congr c hφ _ hmono
        rw [key, h₃, ← Quiver.Path.comp_assoc]
        rfl

/-- The sequence of a chain without an object, from a splitting of the sequence of the chain there.
-/
theorem chainSeq_removeNth {c : MorphismChain f (m + 1)} {i : Fin (m + 1)} {a b d : C}
    {p : Quiver.Path x a} {g : a ⟶ b} {h : b ⟶ d} {q : Quiver.Path d y}
    (hc : chainSeq c = (p.cons g).comp (h.toPath.comp q)) (hp : p.length = i) :
    chainSeq (c.removeNth i) = (p.cons (g ≫ h)).comp q := by
  obtain ⟨a', b', d', p', g', h', q', h₁, h₂, h₃⟩ := exists_chainSeq_removeNth c i
  obtain ⟨rfl, h₄, h₅⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ _ _ (h₁.symm.trans hc)
    (congrArg (· + 1) (h₂.trans hp.symm))
  obtain ⟨rfl, h₆, h₇⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ _ _ (eq_of_heq h₅) rfl
  have h₄' := eq_of_heq h₄
  obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h₄'
  obtain rfl := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h₄')
  obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h₄')
  obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq h₆))
  obtain rfl := eq_of_heq h₇
  exact h₃

/-- Chains after an object through equal selections of objects have the same sequence. -/
theorem chainSeq_restrictAfter_congr (c : MorphismChain f m) (i : Fin m) {m₁ m₂ : ℕ} (e : m₁ = m₂)
    {φ : Fin m₁ → Fin m} {φ' : Fin m₂ → Fin m} (h : ∀ l, (φ l : ℕ) = φ' (Fin.cast e l))
    (hφ : StrictMono φ) (hφ' : StrictMono φ') (hi : ∀ l, i < φ l) (hi' : ∀ l, i < φ' l) :
    chainSeq (c.restrictAfter i φ hφ hi) = chainSeq (c.restrictAfter i φ' hφ' hi') := by
  subst e
  obtain rfl : φ = φ' := funext fun l => Fin.ext (h l)
  rfl

/-- The sequence of a chain is that of its part up to one of its objects followed by that of the
part from there on. -/
theorem chainSeq_eq_comp : ∀ {m : ℕ} {x y : C} {f : x ⟶ y} (c : MorphismChain f m) (i : Fin m),
    chainSeq c = (chainSeq (c.before i)).comp (chainSeq (c.after i)) := by
  intro m
  induction m with
  | zero => exact fun _ i => i.elim0
  | succ m ih =>
    intro x y f c i
    refine Fin.cases ?_ (fun j => ?_) i
    · refine congrArg ((c.above 0).toPath.comp ·)
        (chainSeq_restrictAfter_congr c 0 (show m = m + 1 - (0 + 1) by omega) (fun l => ?_) _ _ _ _)
      show (l : ℕ) + 1 = 0 + 1 + l
      omega
    · have hb : chainSeq (c.before j.succ) =
          (c.above 0).toPath.comp (chainSeq ((tail c).before j)) := rfl
      have ha : chainSeq (c.after j.succ) = chainSeq ((tail c).after j) :=
        chainSeq_restrictAfter_congr c j.succ
          (show m + 1 - (j + 1 + 1) = m - (j + 1) by omega) (fun l => by
            show (j : ℕ) + 1 + 1 + l = (j : ℕ) + 1 + l + 1
            omega) _ _ _ _
      exact (congrArg ((c.above 0).toPath.comp ·) (ih (tail c) j)).trans
        ((Quiver.Path.comp_assoc _ _ _).symm.trans (congrArg₂ Quiver.Path.comp hb.symm ha.symm))

/-- The objects of a chain with one more morphism in front. -/
def consObj (c : MorphismChain f m) : Fin (m + 1) → C :=
  Fin.cases x c.obj

/-- The composites between the objects of a chain with one more morphism in front. -/
def consBetween (c : MorphismChain f m) :
    ∀ (j i : Fin (m + 1)), i < j → (consObj c i ⟶ consObj c j) :=
  Fin.cases (fun i h => absurd h (Fin.not_lt_zero i)) fun j =>
    Fin.cases (fun _ => c.above j) fun _ h => c.between (Fin.succ_lt_succ_iff.1 h)

/-- The composites from the first object of a chain with one more morphism in front. -/
def consAbove (g : z ⟶ x) (c : MorphismChain f m) : ∀ i : Fin (m + 1), z ⟶ consObj c i :=
  Fin.cases g fun i => g ≫ c.above i

/-- The composites to the last object of a chain with one more morphism in front. -/
def consBelow (c : MorphismChain f m) : ∀ i : Fin (m + 1), consObj c i ⟶ y :=
  Fin.cases f c.below

/-- The composites of a chain with one more morphism in front are compatible. -/
theorem consAbove_between (g : z ⟶ x) (c : MorphismChain f m) : ∀ (j i : Fin (m + 1)) (h : i < j),
    consAbove g c i ≫ consBetween c j i h = consAbove g c j :=
  Fin.cases (fun i h => absurd h (Fin.not_lt_zero i)) fun _ => Fin.cases (fun _ => rfl) fun i _ =>
    (Category.assoc g (c.above i) _).trans (congrArg (g ≫ ·) (c.above_between _))

/-- A chain with one more morphism in front. -/
def cons (hC : HasNoIdentityComposites C) {g : z ⟶ x} (hg : ¬ IsIdentityMorphism g)
    (c : MorphismChain f m) : MorphismChain (g ≫ f) (m + 1) where
  obj := consObj c
  above := consAbove g c
  below := consBelow c
  between {i j} h := consBetween c j i h
  above_below := Fin.cases rfl fun i =>
    (Category.assoc g (c.above i) (c.below i)).trans (congrArg (g ≫ ·) (c.above_below i))
  above_between {i j} := consAbove_between g c j i
  between_below {i j} := Fin.cases (motive := fun j => ∀ i (h : i < j),
      consBetween c j i h ≫ consBelow c j = consBelow c i)
    (fun i h => absurd h (Fin.not_lt_zero i))
    (fun j => Fin.cases (fun _ => c.above_below j) fun _ _ => c.between_below _) j i
  between_between {i j l} := Fin.cases (motive := fun l => ∀ j i (h : i < j) (h' : j < l),
      consBetween c j i h ≫ consBetween c l j h' = consBetween c l i (h.trans h'))
    (fun j _ _ h => absurd h (Fin.not_lt_zero j))
    (fun _ => Fin.cases (fun i h => absurd h (Fin.not_lt_zero i)) fun _ =>
      Fin.cases (fun _ _ => c.above_between _) fun _ _ _ => c.between_between _ _) l j i
  not_isIdentity := hC g f hg c.not_isIdentity
  not_isIdentity_above := Fin.cases hg fun i => hC g _ hg (c.not_isIdentity_above i)
  not_isIdentity_below := Fin.cases c.not_isIdentity c.not_isIdentity_below
  not_isIdentity_between {i j} := Fin.cases (motive := fun j => ∀ i (h : i < j),
      ¬ IsIdentityMorphism (consBetween c j i h)) (fun i h => absurd h (Fin.not_lt_zero i))
    (fun j => Fin.cases (fun _ => c.not_isIdentity_above j) fun _ _ => c.not_isIdentity_between _)
    j i

/-- The chain of one morphism. -/
def single (hf : ¬ IsIdentityMorphism f) : MorphismChain f 0 where
  obj i := i.elim0
  above i := i.elim0
  below i := i.elim0
  between {i} := i.elim0
  above_below i := i.elim0
  above_between {i} := i.elim0
  between_below {i} := i.elim0
  between_between {i} := i.elim0
  not_isIdentity := hf
  not_isIdentity_above i := i.elim0
  not_isIdentity_below i := i.elim0
  not_isIdentity_between {i} := i.elim0

/-- Every nonempty sequence of non-identity morphisms is the sequence of a chain. -/
theorem exists_chainSeq_eq (hC : HasNoIdentityComposites C) {x y : C} (p : Quiver.Path x y)
    (hp : NoIdentity p) (h0 : 0 < p.length) :
    ∃ (m : ℕ) (f : x ⟶ y) (c : MorphismChain f m), chainSeq c = p := by
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y), p.length = n + 1 → NoIdentity p →
      ∃ (f : x ⟶ y) (c : MorphismChain f n), chainSeq c = p by
    obtain ⟨n, hn⟩ : ∃ n, p.length = n + 1 := ⟨p.length - 1, by omega⟩
    exact ⟨n, key n p hn hp⟩
  intro n
  induction n with
  | zero =>
    intro x y p hl hp
    obtain ⟨a, g, q, rfl⟩ := exists_eq_toPath_comp p (by omega)
    rw [noIdentity_comp, noIdentity_toPath] at hp
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
    obtain rfl := Quiver.Path.eq_of_length_zero q (by omega)
    obtain rfl := Quiver.Path.eq_nil_of_length_zero q (by omega)
    exact ⟨g, single fun ⟨h, e⟩ => hp.1 h e, rfl⟩
  | succ n ih =>
    intro x y p hl hp
    obtain ⟨a, g, q, rfl⟩ := exists_eq_toPath_comp p (by omega)
    rw [noIdentity_comp, noIdentity_toPath] at hp
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl
    obtain ⟨f, c, rfl⟩ := ih q (by omega) hp.2
    exact ⟨_, cons hC (fun ⟨h, e⟩ => hp.1 h e) c, rfl⟩

/-- Equal chains have equal objects and composites. -/
theorem heq_fields {a a' b : C} {g : a ⟶ b} {g' : a' ⟶ b} (ha : a = a') (hg : HEq g g')
    {c : MorphismChain g m} {c' : MorphismChain g' m} (hc : HEq c c') :
    c.obj = c'.obj ∧ (∀ i, HEq (c.above i) (c'.above i)) ∧ (∀ i, HEq (c.below i) (c'.below i)) ∧
      ∀ (i j : Fin m) (h : i < j), HEq (c.between h) (c'.between h) := by
  subst ha
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hc
  exact ⟨rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ _ _ => HEq.rfl⟩

/-- Two chains with the same objects and the same composites are equal. -/
theorem chain_ext {c c' : MorphismChain f m} (ho : c.obj = c'.obj)
    (ha : ∀ i, HEq (c.above i) (c'.above i)) (hb : ∀ i, HEq (c.below i) (c'.below i))
    (hi : ∀ (i j : Fin m) (h : i < j), HEq (c.between h) (c'.between h)) : c = c' := by
  obtain ⟨o, a, b, t, _, _, _, _, _, _, _, _⟩ := c
  obtain ⟨o', a', b', t', _, _, _, _, _, _, _, _⟩ := c'
  obtain rfl : o = o' := ho
  obtain rfl : a = a' := funext fun i => eq_of_heq (ha i)
  obtain rfl : b = b' := funext fun i => eq_of_heq (hb i)
  obtain rfl : @t = @t' := by
    funext i j h
    exact eq_of_heq (hi i j h)
  rfl

/-- A chain is determined by its first morphism and the part after its first object. -/
theorem eq_of_tail {c c' : MorphismChain f (m + 1)} (ho : c.obj 0 = c'.obj 0)
    (ha : HEq (c.above 0) (c'.above 0)) (hb : HEq (c.below 0) (c'.below 0))
    (ht : HEq (tail c) (tail c')) : c = c' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := heq_fields ho hb ht
  have hobj : c.obj = c'.obj := funext (Fin.cases ho fun i => congrFun h₁ i)
  have key : ∀ {a a' b b' : C} {g : x ⟶ a} {g' : x ⟶ a'} {h : a ⟶ b} {h' : a' ⟶ b'}, a = a' →
      b = b' → HEq g g' → HEq h h' → HEq (g ≫ h) (g' ≫ h') := by
    rintro a _ b _ g g' h h' rfl rfl hg hh
    rw [eq_of_heq hg, eq_of_heq hh]
  have habove : ∀ i, HEq (c.above i) (c'.above i) := Fin.cases ha fun i => by
    rw [← c.above_between (Fin.succ_pos i), ← c'.above_between (Fin.succ_pos i)]
    exact key ho (congrFun hobj i.succ) ha (h₂ i)
  have hbetween : ∀ (j i : Fin (m + 1)) (h : i < j), HEq (c.between h) (c'.between h) :=
    Fin.cases (fun i h => absurd h (Fin.not_lt_zero i)) fun j =>
      Fin.cases (fun _ => h₂ j) fun i h => h₄ i j (Fin.succ_lt_succ_iff.1 h)
  exact chain_ext hobj habove (Fin.cases hb h₃) fun i j => hbetween j i

/-- The sequence of a chain determines the chain. -/
theorem heq_of_chainSeq_eq : ∀ {m : ℕ} {x x' y : C} {f : x ⟶ y} {f' : x' ⟶ y}
    {c : MorphismChain f m} {c' : MorphismChain f' m}, x = x' → HEq (chainSeq c) (chainSeq c') →
      HEq f f' ∧ HEq c c' := by
  intro m
  induction m with
  | zero =>
    rintro x _ y f f' c c' rfl h
    have hf : f = f' := by
      rw [← composePath_chainSeq c, ← composePath_chainSeq c', eq_of_heq h]
    subst hf
    exact ⟨HEq.rfl, heq_of_eq (chain_ext (funext fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) fun i => i.elim0)⟩
  | succ m ih =>
    rintro x _ y f f' c c' rfl h
    have hf : f = f' := by
      rw [← composePath_chainSeq c, ← composePath_chainSeq c', eq_of_heq h]
    subst hf
    obtain ⟨ho, h₁, h₂⟩ := Quiver.Path.eq_of_comp_eq_comp_of_length_eq _ _ _ _ (eq_of_heq h) rfl
    obtain ⟨h₃, h₄⟩ := ih ho h₂
    have key : ∀ {a a' : C} {g : x ⟶ a} {g' : x ⟶ a'}, a = a' → HEq g.toPath g'.toPath →
        HEq g g' := by
      rintro a _ g g' rfl hg
      exact Quiver.Path.hom_heq_of_cons_eq_cons (eq_of_heq hg)
    exact ⟨HEq.rfl, heq_of_eq (eq_of_tail ho (key ho h₁) h₃ h₄)⟩

end Published3.Links.ChainSequences
