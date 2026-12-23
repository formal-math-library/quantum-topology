/-
Local moves of towers keep the crossings and the points outside their block.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotAssociator

/-!
# Crossings and points under local moves

A local move of a tower comes from a chain map of the whole tower that keeps the crossings and the
points of the stages below and above its block, and those of the block that the map of the block
keeps.

## Main definitions

* `FoamCat.Spot`, `FoamCat.Keeps`: crossings and points, kept by a chain map.
* `FoamCat.towerSpot`: the crossings and the points of a tower.

## Main results

* `FoamCat.IsLocalMove.exists_keeps`: local moves.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c d : ℕ}

section Spot

/-- A crossing or a point of a complex. -/
abbrev Spot (X : TangleKom k n) : Type := SpotState X ⊕ SpotDot X

/-- The chain map keeps a crossing or a point. -/
def Keeps {X Y : TangleKom k n} (f : X.1 ⟶ Y.1) : Spot X → Spot Y → Prop
  | .inl s, .inl t => KeepsState f s t
  | .inr A, .inr B => CarriesDot f A B
  | _, _ => False

variable {X Y Z : TangleKom k n}

theorem Keeps.id : ∀ s : Spot X, Keeps (𝟙 X.1) s s
  | .inl s => KeepsState.id s
  | .inr A => CarriesDot.id A

theorem Keeps.comp {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} : ∀ {s : Spot X} {t : Spot Y} {u : Spot Z},
    Keeps f s t → Keeps g t u → Keeps (f ≫ g) s u
  | .inl _, .inl _, .inl _, h, h' => KeepsState.comp h h'
  | .inr _, .inr _, .inr _, h, h' => CarriesDot.comp h h'

theorem Keeps.inv {e : X.1 ≅ Y.1} : ∀ {s : Spot X} {t : Spot Y}, Keeps e.hom s t → Keeps e.inv t s
  | .inl _, .inl _, h => KeepsState.inv h
  | .inr _, .inr _, h => CarriesDot.inv h

end Spot

section Stack

/-- A crossing or a point of the upper factor of a stack. -/
def Spot.upper {X : TangleKom k (b + c)} (s : Spot X) (Y : TangleKom k (a + b)) :
    Spot (X.stack Y) :=
  s.map (SpotState.upper · Y) (SpotDot.stack · (noDot Y))

/-- A crossing or a point of the lower factor of a stack. -/
def Spot.lower (X : TangleKom k (b + c)) {Y : TangleKom k (a + b)} (s : Spot Y) :
    Spot (X.stack Y) :=
  s.map (SpotState.lower X) (noDot X).stack

variable {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}

theorem Keeps.upper {f : X.1 ⟶ X'.1} (g : Y.1 ⟶ Y'.1) : ∀ {s : Spot X} {s' : Spot X'},
    Keeps f s s' → Keeps (stackHom f g) (s.upper Y) (s'.upper Y')
  | .inl _, .inl _, h => KeepsState.upper h g
  | .inr _, .inr _, h => CarriesDot.stack h (carriesDot_noDot g)

theorem Keeps.lower (f : X.1 ⟶ X'.1) {g : Y.1 ⟶ Y'.1} : ∀ {s : Spot Y} {s' : Spot Y'},
    Keeps g s s' → Keeps (stackHom f g) (.lower X s) (.lower X' s')
  | .inl _, .inl _, h => KeepsState.lower f h
  | .inr _, .inr _, h => CarriesDot.stack (carriesDot_noDot f) h

end Stack

/-- No dots, stacked. -/
theorem noDot_stack (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    (noDot X).stack (noDot Y) = noDot (X.stack Y) := by
  funext i z
  refine Eq.trans (congrArg (stackArcs a b c).dotMap (funext fun j => ?_))
    ((stackArcs a b c).dotMap_id (isDrawable_stackArcs a b c))
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

section Assoc

variable {P : TangleKom k (c + d)} {Q : TangleKom k (b + c)} {T : TangleKom k (a + b)}

theorem keeps_stackAssociator_upper : ∀ s : Spot P,
    Keeps (stackAssociator k a b c d P Q T).hom ((s.upper Q).upper T) (s.upper (Q.stack T))
  | .inl s => keepsState_stackAssociator_upper s
  | .inr A => by
    have h := carriesDot_stackAssociator A (noDot Q) (noDot T)
    rwa [noDot_stack] at h

theorem keeps_stackAssociator_middle : ∀ s : Spot Q,
    Keeps (stackAssociator k a b c d P Q T).hom ((Spot.lower P s).upper T) (.lower P (s.upper T))
  | .inl s => keepsState_stackAssociator_middle s
  | .inr A => carriesDot_stackAssociator (noDot P) A (noDot T)

theorem keeps_stackAssociator_lower : ∀ s : Spot T,
    Keeps (stackAssociator k a b c d P Q T).hom (.lower (P.stack Q) s) (.lower P (.lower Q s))
  | .inl s => keepsState_stackAssociator_lower s
  | .inr A => by
    have h := carriesDot_stackAssociator (noDot P) (noDot Q) A
    rwa [noDot_stack] at h

end Assoc

section Cast

/-- A crossing or a point of a complex whose number of points on top is renamed. -/
def Spot.castTop {b' : ℕ} (h : b = b') {X : TangleKom k (a + b)} (s : Spot X) :
    Spot (castTop h X) :=
  s.map (SpotState.castTop h) (SpotDot.castTop h)

theorem Spot.castTop_rfl {X : TangleKom k (a + b)} : ∀ s : Spot X, s.castTop rfl = s
  | .inl _ => rfl
  | .inr _ => rfl

theorem Keeps.transportHom {b₁ b₂ c₁ c₂ : ℕ} {e : b₁ = c₁} {e' : b₂ = c₂} {q : b₂ = b₁}
    {p : c₂ = c₁} {A : TangleKom k (a + c₁)} {A' : TangleKom k (a + c₂)} {X : TangleKom k (a + b₁)}
    {X' : TangleKom k (a + b₂)} {α : A.1 ≅ (FoamCat.castTop e X).1}
    {α' : A'.1 ≅ (FoamCat.castTop e' X').1} {f : X.1 ⟶ (FoamCat.castTop q X').1} {s : Spot A}
    {s' : Spot A'} {t : Spot X} {t' : Spot X'} (h : Keeps α.hom s (t.castTop e))
    (h' : Keeps α'.hom s' (t'.castTop e')) (hf : Keeps f t (t'.castTop q)) :
    Keeps (FoamCat.transportHom e e' q p α α' f) s (s'.castTop p) := by
  subst e e' q
  simp only [Spot.castTop_rfl] at *
  exact h.comp (hf.comp h'.inv)

variable {b' c' : ℕ}

theorem Keeps.stackAboveHom_upper {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')}
    {h : c' = c} {g : X.1 ⟶ (FoamCat.castTop h X').1} {s : Spot X} {s' : Spot X'}
    (hg : Keeps g s (s'.castTop h)) (Y : TangleKom k (a + b)) :
    Keeps (stackAboveHom Y h g) (s.upper Y) ((s'.upper Y).castTop h) := by
  subst h
  simp only [Spot.castTop_rfl] at *
  exact hg.upper _

theorem Keeps.stackAboveHom_lower {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')}
    {h : c' = c} (g : X.1 ⟶ (FoamCat.castTop h X').1) {Y : TangleKom k (a + b)} (s : Spot Y) :
    Keeps (stackAboveHom Y h g) (.lower X s) ((Spot.lower X' s).castTop h) := by
  subst h
  simp only [Spot.castTop_rfl] at *
  exact (Keeps.id s).lower _

end Cast

section Tower

/-- The number of a crossing of a word, or the level and the place of a point. -/
abbrev WordSpot : Type := ℕ ⊕ ℕ × ℕ

variable (k) in
/-- The crossings and the points of a stage. -/
def stageSpot (n : ℕ) (s : TowerStage) (x : WordSpot) : Spot (s.toKom k n) :=
  x.map (stageState k n s) fun q => stageSpotDot k n s q.1 q.2

variable (k) in
/-- The crossings and the points of the stage number `j` of a tower. -/
def towerSpot (n : ℕ) (S : List TowerStage) (j : ℕ) (x : WordSpot) : Spot (towerComplex k n S) :=
  x.map (towerState k n S j) fun q => towerDot k n S j q.1 q.2

theorem towerSpot_cons_zero (n : ℕ) (s t : TowerStage) (S : List TowerStage) : ∀ x : WordSpot,
    towerSpot k n (s :: t :: S) 0 x =
      .lower (towerComplex k (wordAfter n s.word) (t :: S)) (stageSpot k n s x)
  | .inl _ => rfl
  | .inr _ => rfl

theorem towerSpot_cons_succ (n : ℕ) (s t : TowerStage) (S : List TowerStage) (j : ℕ) :
    ∀ x : WordSpot, towerSpot k n (s :: t :: S) (j + 1) x =
      (towerSpot k (wordAfter n s.word) (t :: S) j x).upper (s.toKom k n)
  | .inl _ => rfl
  | .inr _ => rfl

theorem towerSpot_singleton (n : ℕ) (s : TowerStage) (j : ℕ) (x : WordSpot) :
    towerSpot k n [s] j x = stageSpot k n s x := by
  cases j <;> cases x <;> rfl

/-- The lowest stage of a tower, as the lower factor of a stack. -/
theorem keeps_towerConsIso_zero (n : ℕ) (s : TowerStage) (x : WordSpot) :
    ∀ {S : List TowerStage} (hS : S ≠ []), Keeps (towerConsIso (k := k) n s hS).hom
      (towerSpot k n (s :: S) 0 x) ((Spot.lower (towerComplex k (wordAfter n s.word) S)
        (stageSpot k n s x)).castTop (towerAfter_cons n s hS).symm)
  | [], h => absurd rfl h
  | t :: S, _ => by
    rw [towerSpot_cons_zero]
    refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
    exact Keeps.id _

/-- The other stages of a tower, as the upper factor of a stack. -/
theorem keeps_towerConsIso_succ (n : ℕ) (s : TowerStage) (j : ℕ) (x : WordSpot) :
    ∀ {S : List TowerStage} (hS : S ≠ []), Keeps (towerConsIso (k := k) n s hS).hom
      (towerSpot k n (s :: S) (j + 1) x) (((towerSpot k (wordAfter n s.word) S j x).upper
        (s.toKom k n)).castTop (towerAfter_cons n s hS).symm)
  | [], h => absurd rfl h
  | t :: S, _ => by
    rw [towerSpot_cons_succ]
    refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
    exact Keeps.id _

/-- A map of the upper part of a tower keeps the stages below. -/
theorem keeps_whiskerBelow_of_lt : ∀ {n : ℕ} (pre : List TowerStage) {M M' : List TowerStage}
    (hM : M ≠ []) (hM' : M' ≠ []) (h : towerAfter (towerAfter n pre) M' =
      towerAfter (towerAfter n pre) M)
    (p : towerAfter n (pre ++ M') = towerAfter n (pre ++ M))
    (g : (towerComplex k (towerAfter n pre) M).1 ⟶
      (FoamCat.castTop h (towerComplex k (towerAfter n pre) M')).1) {j : ℕ} (_ : j < pre.length)
    (x : WordSpot), Keeps (whiskerBelow pre hM hM' h p g) (towerSpot k n (pre ++ M) j x)
      ((towerSpot k n (pre ++ M') j x).castTop p)
  | n, [s], _, _, hM, hM', _, _, g, 0, _, x =>
    Keeps.transportHom (keeps_towerConsIso_zero n s x hM) (keeps_towerConsIso_zero n s x hM')
      (Keeps.stackAboveHom_lower g _)
  | n, s :: _ :: _, _, _, _, _, _, _, _, 0, _, x =>
    Keeps.transportHom (keeps_towerConsIso_zero n s x (List.cons_ne_nil _ _))
      (keeps_towerConsIso_zero n s x (List.cons_ne_nil _ _)) (Keeps.stackAboveHom_lower _ _)
  | n, s :: t :: pre, _, _, hM, hM', h, _, g, j + 1, hj, x =>
    Keeps.transportHom (keeps_towerConsIso_succ n s j x (List.cons_ne_nil _ _))
      (keeps_towerConsIso_succ n s j x (List.cons_ne_nil _ _))
      (Keeps.stackAboveHom_upper (keeps_whiskerBelow_of_lt (t :: pre) hM hM' h _ g
        (Nat.lt_of_succ_lt_succ hj) x) _)

/-- A map of the upper part of a tower, extended to the tower, keeps what it keeps. -/
theorem Keeps.whiskerBelow : ∀ {n : ℕ} (pre : List TowerStage) {M M' : List TowerStage}
    (hM : M ≠ []) (hM' : M' ≠ []) (h : towerAfter (towerAfter n pre) M' =
      towerAfter (towerAfter n pre) M)
    (p : towerAfter n (pre ++ M') = towerAfter n (pre ++ M))
    {g : (towerComplex k (towerAfter n pre) M).1 ⟶
      (FoamCat.castTop h (towerComplex k (towerAfter n pre) M')).1} {i i' : ℕ} {x x' : WordSpot}
    (_ : Keeps g (towerSpot k _ M i x) ((towerSpot k _ M' i' x').castTop h)),
    Keeps (FoamCat.whiskerBelow pre hM hM' h p g) (towerSpot k n (pre ++ M) (pre.length + i) x)
      ((towerSpot k n (pre ++ M') (pre.length + i') x').castTop p)
  | _, [], _, _, _, _, _, _, _, i, i', _, _, hg => by
    rw [List.length_nil, Nat.zero_add, Nat.zero_add]
    exact hg
  | n, [s], _, _, hM, hM', h, p, g, i, i', x, x', hg => by
    rw [List.length_singleton, Nat.add_comm 1 i, Nat.add_comm 1 i']
    exact Keeps.transportHom (keeps_towerConsIso_succ n s i x hM)
      (keeps_towerConsIso_succ n s i' x' hM') (Keeps.stackAboveHom_upper hg _)
  | n, s :: t :: pre, _, _, hM, hM', h, p, g, i, i', x, x', hg => by
    rw [List.length_cons, Nat.add_right_comm _ 1 i, Nat.add_right_comm _ 1 i']
    exact Keeps.transportHom (keeps_towerConsIso_succ n s _ x (List.cons_ne_nil _ _))
      (keeps_towerConsIso_succ n s _ x' (List.cons_ne_nil _ _))
      (Keeps.stackAboveHom_upper (Keeps.whiskerBelow (t :: pre) hM hM' h _ hg) _)

end Tower

section Block

variable {b' : ℕ}

/-- A crossing or a point of a complex below other stages. -/
def Spot.putOn {X : TangleKom k (n + b)} (s : Spot X) :
    ∀ post : List TowerStage, Spot (putOnTop X post)
  | [] => s
  | w :: R => .lower (towerComplex k b (w :: R)) s

/-- A crossing or a point of stages on top of a complex. -/
def topSpot (X : TangleKom k (n + b)) (post : List TowerStage) (j : ℕ) (x : WordSpot) :
    Spot (putOnTop X post) :=
  match post with
  | [] => .inl fun _ _ => false
  | w :: R => (towerSpot k b (w :: R) j x).upper X

theorem keeps_putOnTopStack_upper (Z : TangleKom k (b + c)) (Y : TangleKom k (a + b))
    (s : Spot Z) : ∀ post : List TowerStage, Keeps (putOnTopStack Z Y post).hom
      ((s.putOn post).upper Y) ((s.upper Y).putOn post)
  | [] => Keeps.id _
  | _ :: _ => keeps_stackAssociator_middle s

theorem keeps_putOnTopStack_lower (Z : TangleKom k (b + c)) (Y : TangleKom k (a + b))
    (s : Spot Y) : ∀ post : List TowerStage, Keeps (putOnTopStack Z Y post).hom
      (.lower (putOnTop Z post) s) ((Spot.lower Z s).putOn post)
  | [] => Keeps.id _
  | _ :: _ => keeps_stackAssociator_lower s

theorem keeps_putOnTopStack_top (Z : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (j : ℕ)
    (x : WordSpot) : ∀ {post : List TowerStage}, post ≠ [] → Keeps (putOnTopStack Z Y post).hom
      ((topSpot Z post j x).upper Y) (topSpot (Z.stack Y) post j x)
  | [], h => absurd rfl h
  | _ :: _, _ => keeps_stackAssociator_upper _

theorem Keeps.stackOnIso_upper {c' : ℕ} {h : c' = c} {X : TangleKom k (b + c)}
    {X' : TangleKom k (b + c')} {Y : TangleKom k (a + b)} {W : TangleKom k (a + c')}
    {e : X.1 ≅ (FoamCat.castTop h X').1} {e' : (X'.stack Y).1 ≅ W.1} {s : Spot X} {t : Spot X'}
    {w : Spot W} (hs : Keeps e.hom s (t.castTop h)) (ht : Keeps e'.hom (t.upper Y) w) :
    Keeps (stackOnIso h Y e e').hom (s.upper Y) (w.castTop h) := by
  subst h
  simp only [Spot.castTop_rfl] at *
  exact (hs.upper _).comp ht

theorem Keeps.stackOnIso_lower {c' : ℕ} {h : c' = c} {X : TangleKom k (b + c)}
    {X' : TangleKom k (b + c')} {Y : TangleKom k (a + b)} {W : TangleKom k (a + c')}
    (e : X.1 ≅ (FoamCat.castTop h X').1) {e' : (X'.stack Y).1 ≅ W.1} {s : Spot Y}
    {w : Spot W} (hs : Keeps e'.hom (.lower X' s) w) :
    Keeps (stackOnIso h Y e e').hom (.lower X s) (w.castTop h) := by
  subst h
  simp only [Spot.castTop_rfl] at *
  exact ((Keeps.id s).lower e.hom).comp hs

/-- The stages below a place of a tower, split there. -/
theorem keeps_towerSplit_of_lt (post : List TowerStage) (x : WordSpot) {n : ℕ} (s : TowerStage)
    (B : List TowerStage)
    (h : towerAfter (towerAfter n (s :: B)) post = towerAfter n (s :: B ++ post)) {j : ℕ}
    (hj : j ≤ B.length) : Keeps (towerSplit (k := k) post s B h).hom
      (towerSpot k n (s :: B ++ post) j x)
      (((towerSpot k n (s :: B) j x).putOn post).castTop h) := by
  induction B generalizing n s j with
  | nil =>
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    rw [towerSpot_singleton]
    cases post with
    | nil =>
      refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
      exact (congrArg (Keeps _ · _) (towerSpot_singleton n s 0 x)).mpr (Keeps.id _)
    | cons w R =>
      refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
      exact (congrArg (Keeps _ · _) (towerSpot_cons_zero n s w R x)).mpr (Keeps.id _)
  | cons t B ih =>
    cases j with
    | zero =>
      rw [towerSpot_cons_zero]
      exact (congrArg (Keeps _ · _) (towerSpot_cons_zero n s t (B ++ post) x)).mpr
        (Keeps.stackOnIso_lower _ (keeps_putOnTopStack_lower _ _ _ post))
    | succ j =>
      rw [towerSpot_cons_succ]
      exact (congrArg (Keeps _ · _) (towerSpot_cons_succ n s t (B ++ post) j x)).mpr
        (Keeps.stackOnIso_upper (ih t h (Nat.le_of_succ_le_succ hj))
          (keeps_putOnTopStack_upper _ _ _ post))

/-- The stages above a place of a tower, split there. -/
theorem keeps_towerSplit_top {post : List TowerStage} (hpost : post ≠ []) (j : ℕ) (x : WordSpot)
    {n : ℕ} (s : TowerStage) (B : List TowerStage)
    (h : towerAfter (towerAfter n (s :: B)) post = towerAfter n (s :: B ++ post)) :
    Keeps (towerSplit (k := k) post s B h).hom (towerSpot k n (s :: B ++ post) (B.length + 1 + j) x)
      ((topSpot (towerComplex k n (s :: B)) post j x).castTop h) := by
  induction B generalizing n s with
  | nil =>
    cases post with
    | nil => exact absurd rfl hpost
    | cons w R =>
      refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
      rw [List.length_nil, Nat.zero_add, Nat.add_comm 1 j]
      exact (congrArg (Keeps _ · _) (towerSpot_cons_succ n s w R j x)).mpr (Keeps.id _)
  | cons t B ih =>
    rw [List.length_cons, Nat.add_right_comm _ 1 j]
    exact (congrArg (Keeps _ · _) (towerSpot_cons_succ n s t (B ++ post) _ x)).mpr
      (Keeps.stackOnIso_upper (ih t h) (keeps_putOnTopStack_top _ _ j x hpost))

theorem Keeps.putOnTopHom {q : b' = b} {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    {Ψ : X.1 ⟶ (FoamCat.castTop q X').1} {s : Spot X} {s' : Spot X'}
    (h : Keeps Ψ s (s'.castTop q)) (post : List TowerStage) :
    Keeps (FoamCat.putOnTopHom q Ψ post) (s.putOn post)
      ((s'.putOn post).castTop (congrArg (fun b => towerAfter b post) q)) := by
  subst q
  simp only [Spot.castTop_rfl] at *
  exact match post with
  | [] => h
  | _ :: _ => h.lower _

theorem keeps_putOnTopHom_top {q : b' = b} {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    (Ψ : X.1 ⟶ (FoamCat.castTop q X').1) {post : List TowerStage} (hpost : post ≠ []) (j : ℕ)
    (x : WordSpot) : Keeps (FoamCat.putOnTopHom q Ψ post) (topSpot X post j x)
      ((topSpot X' post j x).castTop (congrArg (fun b => towerAfter b post) q)) := by
  subst q
  simp only [Spot.castTop_rfl] at *
  exact match post, hpost with
  | [], h => absurd rfl h
  | _ :: _, _ => (Keeps.id _).upper _

theorem Keeps.castTopMap {b₁ b₂ : ℕ} {h₁ : b₁ = b} {h₂ : b₂ = b} {p : b₂ = b₁}
    {X : TangleKom k (n + b₁)} {X' : TangleKom k (n + b₂)} {f : X.1 ⟶ (FoamCat.castTop p X').1}
    {s : Spot X} {s' : Spot X'} (h : Keeps f s (s'.castTop p)) :
    Keeps (FoamCat.castTopMap h₁ h₂ p f) (s.castTop h₁) (s'.castTop h₂) := by
  subst h₁ h₂
  simp only [Spot.castTop_rfl] at *
  exact h

/-- **A local move comes from a chain map that keeps all crossings and points outside its block**,
and those of the block that the map of the block keeps. -/
theorem IsLocalMove.exists_keeps {pre post : List TowerStage} {s s' : TowerStage}
    {B B' : List TowerStage}
    {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (FoamCat.castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (hf : IsLocalMove pre post Ψ f) :
    ∃ F : (FoamCat.castTop hS (towerComplex k n S)).1 ⟶
        (FoamCat.castTop hS' (towerComplex k n S')).1,
      f = (tangleClass k _).map F ∧
      (∀ j < pre.length, ∀ x, Keeps F ((towerSpot k n S j x).castTop hS)
        ((towerSpot k n S' j x).castTop hS')) ∧
      (∀ j < post.length, ∀ x, Keeps F
        ((towerSpot k n S (pre.length + (B.length + 1 + j)) x).castTop hS)
        ((towerSpot k n S' (pre.length + (B'.length + 1 + j)) x).castTop hS')) ∧
      ∀ i ≤ B.length, ∀ i' ≤ B'.length, ∀ x x',
        Keeps Ψ (towerSpot k _ (s :: B) i x) ((towerSpot k _ (s' :: B') i' x').castTop q) →
          Keeps F ((towerSpot k n S (pre.length + i) x).castTop hS)
            ((towerSpot k n S' (pre.length + i') x').castTop hS') := by
  obtain ⟨e, e', h, h', rfl⟩ := hf
  subst e e'
  refine ⟨_, (Category.id_comp _).trans (Category.comp_id _), fun j hj x => ?_, fun j hj x => ?_,
    fun i hi i' hi' x x' hx => ?_⟩
  · exact Keeps.castTopMap (keeps_whiskerBelow_of_lt pre _ _ h h' _ hj x)
  · have hpost : post ≠ [] := fun e => by simp [e] at hj
    exact Keeps.castTopMap (Keeps.whiskerBelow pre _ _ h h' (Keeps.transportHom
      (keeps_towerSplit_top hpost j x s B _) (keeps_towerSplit_top hpost j x s' B' _)
      (keeps_putOnTopHom_top Ψ hpost j x)))
  · exact Keeps.castTopMap (Keeps.whiskerBelow pre _ _ h h' (Keeps.transportHom
      (keeps_towerSplit_of_lt post x s B _ hi) (keeps_towerSplit_of_lt post x' s' B' _ hi')
      (hx.putOnTopHom post)))

end Block

end FoamCat

end
