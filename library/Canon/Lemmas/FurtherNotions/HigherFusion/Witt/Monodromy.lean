/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Constant
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OverCorner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Completion
import Canon.Lemmas.ShortProofs.HigherFusion.CentralObject
import Canon.Lemmas.ShortProofs.WittVertices.Comparison

/-!
# Monodromy of Witt equivalences

A monodromy of contexts in a groupoid `G` carries contexts on one object to objects of `G`, weak
equivalences between them and Witt equivalences to arrows.  All composites of such arrows are given
by one Witt equivalence and weak equivalences at its ends.  At super vector spaces there is only one
Witt equivalence, so the composites that are loops there are trivial.

## Main definitions and results

* `BimoduleContext.Monodromy k G`: a monodromy of contexts in `G`.
* `BimoduleContext.Monodromy.IsComposite`: composites of arrows of weak equivalences and of Witt
  equivalences.
* `BimoduleContext.Monodromy.IsComposite.eq_id`: composites that are loops at super vector spaces
  are trivial.
-/

universe u v w

open CategoryTheory HigherFusion

variable {k : Type u} [Field k]

namespace FurtherProofs.MultifusionClassification.BimoduleContext

/-- In a groupoid the composite of two arrows that factor through a cospan. -/
theorem comp_eq_of_cospan {G : Type w} [Groupoid.{v} G] {a₀ a₁ b₀ b₁ z t₀ t₁ t₂ c : G}
    (x : a₀ ⟶ a₁) (a : a₁ ⟶ z) (r : a₁ ⟶ b₀) (y : b₀ ⟶ b₁) (v : z ⟶ c) (t : c ⟶ b₁)
    (e : inv a ≫ r ≫ y = v ≫ t) (τ : t₀ ⟶ z) (p : t₀ ⟶ t₁) (q : t₀ ⟶ t₂) (s₁ : t₁ ⟶ a₀)
    (s₂ : t₂ ⟶ c) (e₁ : (inv τ ≫ p) ≫ s₁ = inv a ≫ inv x) (e₂ : (inv τ ≫ q) ≫ s₂ = v) :
    x ≫ r ≫ y = inv s₁ ≫ (inv p ≫ q) ≫ s₂ ≫ t := by
  have h₁ : x ≫ a = inv s₁ ≫ inv p ≫ τ := by
    simpa using (congrArg (fun g => inv g) e₁).symm
  rw [IsIso.inv_comp_eq] at e
  rw [e, ← Category.assoc, h₁, ← e₂]
  simp

variable (k) in
/-- A *monodromy* of contexts in a groupoid. -/
structure Monodromy (G : Type w) [Groupoid.{v} G] where
  /-- The objects and the arrows of weak equivalences. -/
  value : BimoduleContext k 0 ⥤ G
  /-- The arrow between two objects of a context. -/
  arrow {n : ℕ} (T : BimoduleContext k n) (i j : Fin (n + 1)) :
    value.obj ((corner i).obj T) ⟶ value.obj ((corner j).obj T)
  /-- Arrows compose. -/
  arrow_comp {n : ℕ} (T : BimoduleContext k n) (i j l : Fin (n + 1)) :
    arrow T i j ≫ arrow T j l = arrow T i l
  /-- Arrows are natural. -/
  naturality {n : ℕ} {T T' : BimoduleContext k n} (Φ : T ⟶ T') (i j : Fin (n + 1)) :
    arrow T i j ≫ value.map ((corner j).map Φ) = value.map ((corner i).map Φ) ≫ arrow T' i j
  /-- The arrows of a restriction. -/
  arrow_reindex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (T : BimoduleContext k n)
    (i j : Fin (m + 1)) : arrow ((reindex f).obj T) i j = arrow T (f i) (f j)

namespace Monodromy

variable {G : Type w} [Groupoid.{v} G] (M : Monodromy k G)

/-- The arrow from an object of a context to itself is trivial. -/
theorem arrow_self {n : ℕ} (T : BimoduleContext k n) (i : Fin (n + 1)) : M.arrow T i i = 𝟙 _ :=
  (cancel_epi (M.arrow T i i)).1 ((M.arrow_comp T i i i).trans (Category.comp_id _).symm)

theorem inv_arrow {n : ℕ} (T : BimoduleContext k n) (i j : Fin (n + 1)) :
    inv (M.arrow T i j) = M.arrow T j i :=
  IsIso.inv_eq_of_hom_inv_id ((M.arrow_comp T i j i).trans (M.arrow_self T i))

/-- Composites of arrows of weak equivalences and of their inverses. -/
inductive IsVertical : ∀ {A B : BimoduleContext k 0}, (M.value.obj A ⟶ M.value.obj B) → Prop
  /-- Weak equivalences. -/
  | map {A B : BimoduleContext k 0} (φ : A ⟶ B) : IsVertical (M.value.map φ)
  /-- Composites. -/
  | comp {A B C : BimoduleContext k 0} {g : M.value.obj A ⟶ M.value.obj B}
      {h : M.value.obj B ⟶ M.value.obj C} :
      IsVertical g → IsVertical h → IsVertical (g ≫ h)
  /-- Inverses. -/
  | inv {A B : BimoduleContext k 0} {g : M.value.obj A ⟶ M.value.obj B} :
      IsVertical g → IsVertical (inv g)

/-- Composites of arrows of weak equivalences, of Witt equivalences and of their inverses. -/
inductive IsComposite : ∀ {A B : BimoduleContext k 0}, (M.value.obj A ⟶ M.value.obj B) → Prop
  /-- Weak equivalences. -/
  | map {A B : BimoduleContext k 0} (φ : A ⟶ B) : IsComposite (M.value.map φ)
  /-- Witt equivalences. -/
  | arrow (T : BimoduleContext k 1) : IsComposite (M.arrow T 0 1)
  /-- Composites. -/
  | comp {A B C : BimoduleContext k 0} {g : M.value.obj A ⟶ M.value.obj B}
      {h : M.value.obj B ⟶ M.value.obj C} :
      IsComposite g → IsComposite h → IsComposite (g ≫ h)
  /-- Inverses. -/
  | inv {A B : BimoduleContext k 0} {g : M.value.obj A ⟶ M.value.obj B} :
      IsComposite g → IsComposite (inv g)

variable {M}

theorem IsVertical.id (A : BimoduleContext k 0) : M.IsVertical (𝟙 (M.value.obj A)) :=
  M.value.map_id A ▸ .map (𝟙 A)

/-! ### Arrows out of a context -/

variable {z z' : BimoduleContext k 0}

variable (M) in
/-- The arrow of a Witt equivalence out of `z`. -/
noncomputable def out (X : OverCorner z) :
    M.value.obj z ⟶ M.value.obj ((corner 1).obj X.left) :=
  inv (M.value.map X.hom) ≫ M.arrow X.left 0 1

theorem out_naturality {X Y : OverCorner z} (f : X ⟶ Y) :
    M.out X ≫ M.value.map ((corner 1).map f.left) = M.out Y := by
  have h : M.value.map X.hom = M.value.map ((corner 0).map f.left) ≫ M.value.map Y.hom := by
    rw [← M.value.map_comp]
    exact congrArg M.value.map (CostructuredArrow.w f).symm
  rw [out, out, Category.assoc, M.naturality f.left 0 1, IsIso.inv_comp_eq, h, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- Connected Witt equivalences out of `z` have the same arrow, up to weak equivalences. -/
theorem exists_out_comp {X Y : OverCorner z} (h : Zigzag X Y) :
    ∃ t, M.IsVertical t ∧ M.out X ≫ t = M.out Y := by
  induction h with
  | refl => exact ⟨𝟙 _, .id _, Category.comp_id _⟩
  | tail _ h ih =>
    obtain ⟨t, ht, e⟩ := ih
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · exact ⟨_, ht.comp (.map ((corner 1).map f.left)), by
        rw [← Category.assoc, e, out_naturality]⟩
    · exact ⟨_, ht.comp (.inv (.map ((corner 1).map f.left))), by
        rw [← Category.assoc, e, ← out_naturality f, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]⟩

variable (M) in
/-- The arrows of Witt equivalences out of `z`, up to weak equivalences. -/
def IsOut (z : BimoduleContext k 0) {C : BimoduleContext k 0}
    (g : M.value.obj z ⟶ M.value.obj C) : Prop :=
  ∃ (X : OverCorner z) (t : M.value.obj ((corner 1).obj X.left) ⟶ M.value.obj C),
    M.IsVertical t ∧ g = M.out X ≫ t

variable {A B C : BimoduleContext k 0}

theorem map_comp_out (θ : z ⟶ z') (X : OverCorner z) :
    M.value.map θ ≫ M.out ((CostructuredArrow.map θ).obj X) = M.out X := by
  have h : M.value.map ((CostructuredArrow.map θ).obj X).hom =
      M.value.map X.hom ≫ M.value.map θ := M.value.map_comp X.hom θ
  simp only [out, h, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  rfl

/-- Weak equivalences out of complete contexts respect the arrows of Witt equivalences. -/
theorem isOut_map_iff (θ : z ⟶ z') (hz : isComplete z) (g : M.value.obj z' ⟶ M.value.obj C) :
    M.IsOut z (M.value.map θ ≫ g) ↔ M.IsOut z' g := by
  constructor
  · rintro ⟨X, t, ht, h⟩
    refine ⟨(CostructuredArrow.map θ).obj X, t, ht, (cancel_epi (M.value.map θ)).1 (h.trans ?_)⟩
    rw [← Category.assoc, map_comp_out]
  · rintro ⟨Y, t, ht, rfl⟩
    obtain ⟨X, hX⟩ := exists_zigzag_map θ hz Y
    obtain ⟨s, hs, h⟩ := exists_out_comp (M := M) hX
    refine ⟨X, s ≫ t, hs.comp ht, ?_⟩
    rw [← h, ← map_comp_out θ X, Category.assoc, Category.assoc]

/-! ### One Witt equivalence -/

variable (M) in
/-- Arrows of one Witt equivalence, up to weak equivalences. -/
def IsNormal (g : M.value.obj A ⟶ M.value.obj B) : Prop :=
  ∃ (X : BimoduleContext k 1) (s : M.value.obj A ⟶ M.value.obj ((corner 0).obj X))
    (t : M.value.obj ((corner 1).obj X) ⟶ M.value.obj B),
    M.IsVertical s ∧ M.IsVertical t ∧ g = s ≫ M.arrow X 0 1 ≫ t

/-- Composites of weak equivalences are normal, with a constant context. -/
theorem IsVertical.isNormal {g : M.value.obj A ⟶ M.value.obj B} (h : M.IsVertical g) :
    M.IsNormal g := by
  let X := (reindex fun _ : Fin 2 => (0 : Fin 1)).obj A
  have e : A = (corner 0).obj X :=
    (Functor.congr_obj (reindex_id 0) A).symm.trans
      (A.reindex_congr fun i => Subsingleton.elim (α := Fin 1) _ _)
  have h₁ : M.arrow X 0 1 = 𝟙 _ := (M.arrow_reindex (fun _ => 0) A 0 1).trans (M.arrow_self A 0)
  refine ⟨X, M.value.map (eqToHom e), CategoryTheory.inv (M.value.map (eqToHom e)) ≫ g, .map _,
    (IsVertical.inv (.map _)).comp h, ?_⟩
  rw [h₁]
  exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (IsIso.hom_inv_id_assoc _ g)).symm

theorem IsNormal.inv {g : M.value.obj A ⟶ M.value.obj B} (h : M.IsNormal g) :
    M.IsNormal (inv g) := by
  obtain ⟨X, s, t, hs, ht, rfl⟩ := h
  refine ⟨(reindex ![1, 0]).obj X, (CategoryTheory.inv t :), (CategoryTheory.inv s :), ht.inv,
    hs.inv, ?_⟩
  have h : M.arrow ((reindex ![1, 0]).obj X) 0 1 = CategoryTheory.inv (M.arrow X 0 1) :=
    (M.arrow_reindex ![1, 0] X 0 1).trans (M.inv_arrow X 0 1).symm
  rw [h, IsIso.inv_comp, IsIso.inv_comp, Category.assoc]
  rfl

/-- Weak equivalences respect the arrows of Witt equivalences out of completions. -/
theorem isOut_iff_of_isVertical {Q : BimoduleContext k 0 ⥤ BimoduleContext k 0} (η : 𝟭 _ ⟶ Q)
    (hQ : ∀ z, isComplete (Q.obj z)) {s : M.value.obj A ⟶ M.value.obj B} (hs : M.IsVertical s)
    (g : M.value.obj (Q.obj B) ⟶ M.value.obj C) :
    M.IsOut (Q.obj A) (inv (M.value.map (η.app A)) ≫ s ≫ M.value.map (η.app B) ≫ g) ↔
      M.IsOut (Q.obj B) g := by
  induction hs with
  | @map A B φ =>
    rw [← isOut_map_iff (Q.map φ) (hQ A) g]
    have h : M.value.map φ ≫ M.value.map (η.app B) =
        M.value.map (η.app A) ≫ M.value.map (Q.map φ) :=
      (M.value.map_comp _ _).symm.trans ((congrArg M.value.map (η.naturality φ)).trans
        (M.value.map_comp _ _))
    refine iff_of_eq (congrArg _ ?_)
    refine (congrArg (CategoryTheory.inv _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) h).trans (Category.assoc _ _ _)))).trans (IsIso.inv_hom_id_assoc _ _)
  | @comp A B C s t _ _ ih ih' =>
    rw [← ih' g, ← ih]
    simp
  | @inv A B s _ ih =>
    rw [← ih]
    simp

variable [IsAlgClosed k] [CharZero k]

/-- **Witt equivalences compose** to one Witt equivalence. -/
theorem isNormal_arrow_comp (X Y : BimoduleContext k 1)
    {r : M.value.obj ((corner 1).obj X) ⟶ M.value.obj ((corner 0).obj Y)} (hr : M.IsVertical r) :
    M.IsNormal (M.arrow X 0 1 ≫ r ≫ M.arrow Y 0 1) := by
  obtain ⟨Q, η, hQ⟩ := exists_completion (k := k)
  let a : (corner 1).obj X ⟶ Q.obj ((corner 1).obj X) := η.app _
  let b : (corner 0).obj Y ⟶ Q.obj ((corner 0).obj Y) := η.app _
  let Y₀ : OverCorner (Q.obj ((corner 0).obj Y)) := .mk b
  obtain ⟨V, t, ht, e⟩ := (isOut_iff_of_isVertical η hQ hr (M.out Y₀)).2
    ⟨Y₀, 𝟙 _, .id _, (Category.comp_id _).symm⟩
  let X₀ : OverCorner (Q.obj ((corner 1).obj X)) := .mk (Y := (reindex ![1, 0]).obj X) a
  obtain ⟨T, τ, h₁, h₂⟩ := exists_common X₀ V
  obtain ⟨t₁, ht₁, e₁⟩ := exists_out_comp (M := M) h₁
  obtain ⟨t₂, ht₂, e₂⟩ := exists_out_comp (M := M) h₂
  have hT : M.arrow ((reindex ![1, 2]).obj T) 0 1 = inv (M.arrow T 0 1) ≫ M.arrow T 0 2 :=
    (M.arrow_reindex ![1, 2] T 0 1).trans ((M.arrow_comp T 1 0 2).symm.trans
      (congrArg (· ≫ _) (M.inv_arrow T 0 1).symm))
  refine ⟨(reindex ![1, 2]).obj T, (CategoryTheory.inv t₁ :), (t₂ ≫ t :), ht₁.inv, ht₂.comp ht,
    (comp_eq_of_cospan (M.arrow X 0 1) (M.value.map a) r (M.arrow Y 0 1) (M.out V) t
      (Eq.trans ?_ e) (M.value.map τ) (M.arrow T 0 1) (M.arrow T 0 2) t₁ t₂
        (Eq.trans ?_ (e₁.trans ?_)) (Eq.trans ?_ e₂)).trans
          (congrArg (fun g => CategoryTheory.inv t₁ ≫ g ≫ t₂ ≫ t) hT.symm)⟩
  · exact congrArg (fun g => CategoryTheory.inv (M.value.map a) ≫ r ≫ g)
      (IsIso.hom_inv_id_assoc (M.value.map b) _).symm
  · exact congrArg (fun g => (CategoryTheory.inv (M.value.map τ) ≫ g) ≫ t₁)
      (M.arrow_reindex ![0, 1] T 0 1).symm
  · exact congrArg (CategoryTheory.inv (M.value.map a) ≫ ·)
      ((M.arrow_reindex ![1, 0] X 0 1).trans (M.inv_arrow X 0 1).symm)
  · exact congrArg (fun g => (CategoryTheory.inv (M.value.map τ) ≫ g) ≫ t₂)
      (M.arrow_reindex ![0, 2] T 0 1).symm

/-- **Every composite is given by one Witt equivalence**, up to weak equivalences. -/
theorem IsComposite.isNormal {g : M.value.obj A ⟶ M.value.obj B} (h : M.IsComposite g) :
    M.IsNormal g := by
  induction h with
  | map φ => exact (IsVertical.map φ).isNormal
  | arrow T => exact ⟨T, 𝟙 _, 𝟙 _, .id _, .id _, by simp⟩
  | comp _ _ ih ih' =>
    obtain ⟨X, s, t, hs, ht, rfl⟩ := ih
    obtain ⟨Y, s', t', hs', ht', rfl⟩ := ih'
    obtain ⟨Z, p, q, hp, hq, e⟩ := isNormal_arrow_comp X Y (ht.comp hs')
    refine ⟨Z, s ≫ p, q ≫ t', hs.comp hp, hq.comp ht', ?_⟩
    have e' := congrArg (fun g => s ≫ g ≫ t') e
    simpa using e'
  | inv _ ih => exact ih.inv

omit [IsAlgClosed k] [CharZero k] in
/-- The ends of a composite of weak equivalences are connected. -/
theorem IsVertical.zigzag {g : M.value.obj A ⟶ M.value.obj B} (h : M.IsVertical g) :
    Zigzag A B := by
  induction h with
  | map φ => exact .of_hom φ
  | comp _ _ ih ih' => exact ih.trans ih'
  | inv _ ih => exact ih.symm

/-! ### Super vector spaces -/

omit [IsAlgClosed k] [CharZero k] in
variable (k) in
/-- Contexts on one object have natural models given by their braided categories. -/
theorem exists_models : ∃ (R : BimoduleContext k 0 ⥤ SVectNondegenerate k)
    (L : SVectNondegenerate k ⥤ BimoduleContext k 0) (_ : R ⋙ L ⟶ 𝟭 _), ∀ A,
      (A.toCentralCat.central.fn 0).IsEquivalence → (R.obj A).embedding.EssSurj := by
  have := ShortProofs.HigherFusion.WittVertices.isRightAdjoint_endUnitFunctor k
  let E := WittContext.endUnitFunctor (k := k)
  refine ⟨toWitt k 0 ⋙ E, E.leftAdjoint ⋙ ofWitt k 0, Functor.whiskerLeft (toWitt k 0)
    (Functor.whiskerRight (Adjunction.ofIsRightAdjoint E).counit (ofWitt k 0)) ≫ toWittTrans k 0,
    fun A hA => ?_⟩
  exact ((isEquivalence_central_iff (.of_hom ((toWittTrans k 0).app A)) 0).2 hA).essSurj

omit [IsAlgClosed k] [CharZero k] in
/-- A loop of weak equivalences at super vector spaces is trivial. -/
theorem IsVertical.eq_id (hA : (A.toCentralCat.central.fn 0).IsEquivalence)
    {g : M.value.obj A ⟶ M.value.obj A} (h : M.IsVertical g) : g = 𝟙 _ := by
  obtain ⟨R, L, ε, hR⟩ := exists_models k
  have key {A B : BimoduleContext k 0} {g : M.value.obj A ⟶ M.value.obj B} (h : M.IsVertical g) :
      ∃ f : R.obj A ⟶ R.obj B, M.value.map (ε.app A) ≫ g =
        M.value.map (L.map f) ≫ M.value.map (ε.app B) := by
    induction h with
    | map φ =>
      exact ⟨R.map φ, (M.value.map_comp _ _).symm.trans
        ((congrArg M.value.map (ε.naturality φ).symm).trans (M.value.map_comp _ _))⟩
    | comp _ _ ih ih' =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨f', hf'⟩ := ih'
      exact ⟨f ≫ f', by
        rw [L.map_comp, M.value.map_comp, Category.assoc, ← hf', ← Category.assoc, hf,
          Category.assoc]⟩
    | @inv A B g _ ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨f', hf', -⟩ := SVectNondegenerate.exists_inverse f
      have h : M.value.map (L.map f) ≫ M.value.map (L.map f') = 𝟙 _ :=
        ((L ⋙ M.value).map_comp f f').symm.trans
          ((hf'.map_eq (L ⋙ M.value)).trans ((L ⋙ M.value).map_id _))
      refine ⟨f', ?_⟩
      rw [← cancel_epi (M.value.map (L.map f)), ← Category.assoc, ← Category.assoc, ← hf, h,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  obtain ⟨f, hf⟩ := key h
  have := hR A hA
  have h' : M.value.map (L.map f) = 𝟙 _ :=
    ((SVectNondegenerate.isIsomorphicCompatibly_of_essSurj f (𝟙 _)).map_eq (L ⋙ M.value)).trans
      ((L ⋙ M.value).map_id _)
  rw [h', Category.id_comp] at hf
  exact (cancel_epi (M.value.map (ε.app A))).1 (hf.trans (Category.comp_id _).symm)

omit [IsAlgClosed k] [CharZero k] in
/-- Connected contexts on two objects have the same arrow, up to weak equivalences. -/
theorem exists_arrow_eq {X Y : BimoduleContext k 1} (h : Zigzag X Y) : ∃ s t,
    M.IsVertical s ∧ M.IsVertical t ∧ M.arrow X 0 1 = s ≫ M.arrow Y 0 1 ≫ t := by
  induction h with
  | refl => exact ⟨𝟙 _, 𝟙 _, .id _, .id _, by simp⟩
  | tail _ h ih =>
    obtain ⟨s, t, hs, ht, e⟩ := ih
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · refine ⟨_, _, hs.comp (.map ((corner 0).map f)),
        (IsVertical.inv (.map ((corner 1).map f))).comp ht, ?_⟩
      have := M.naturality f 0 1
      rw [e, Category.assoc, ← reassoc_of% this]
      simp
    · refine ⟨_, _, hs.comp (.inv (.map ((corner 0).map f))),
        (IsVertical.map ((corner 1).map f)).comp ht, ?_⟩
      have := M.naturality f 0 1
      rw [e, Category.assoc, reassoc_of% this]
      simp

/-- **Composites of Witt equivalences that are loops at super vector spaces are trivial.** -/
theorem IsComposite.eq_id (hA : (A.toCentralCat.central.fn 0).IsEquivalence)
    {g : M.value.obj A ⟶ M.value.obj A} (h : M.IsComposite g) : g = 𝟙 _ := by
  obtain ⟨X, s, t, hs, ht, rfl⟩ := h.isNormal
  have hX (i : Fin 2) : (X.toCentralCat.central.fn i).IsEquivalence := by
    fin_cases i
    · exact (isEquivalence_central_iff hs.zigzag 0).1 hA
    · exact (isEquivalence_central_iff ht.zigzag 0).2 hA
  obtain ⟨s', t', hs', ht', e⟩ := exists_arrow_eq (M := M) (X.zigzag_reindex hX 0)
  have h₁ : M.arrow ((reindex fun _ : Fin 2 => (0 : Fin 2)).obj X) 0 1 = 𝟙 _ :=
    (M.arrow_reindex (fun _ => 0) X 0 1).trans (M.arrow_self X 0)
  rw [e, h₁]
  exact (hs.comp ((hs'.comp (.comp (.id _) ht')).comp ht)).eq_id hA

end Monodromy

end FurtherProofs.MultifusionClassification.BimoduleContext
