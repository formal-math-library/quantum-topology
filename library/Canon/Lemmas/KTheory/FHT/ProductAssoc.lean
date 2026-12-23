/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TensorAssoc
import Canon.Lemmas.KTheory.Banach.FaceProduct
import Canon.Lemmas.KTheory.Banach.FaceSpan
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.KTheory.FHT.ProductFaces

/-!
# Associativity of exterior products

Two bracketings of three twistings by pairings that agree on triples of frames and of operators
give the same product of three classes of rank zero.  Both products are classes on the sections
over triples of frames that give the product of the three classes in the algebra of families on
triples with points at infinity, and classes of rank zero are determined by their images there.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.assoc`: associativity.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X₃ X₁₂ X₂₃ X H₁ H₂ H₃ H₁₂ H₂₃ H P₁ P₂ P₃ P₁₂ P₂₃ P : Type*}
  [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  [TopologicalSpace X₁₂] [MulAction G X₁₂] [ContinuousSMul G X₁₂]
  [TopologicalSpace X₂₃] [MulAction G X₂₃] [ContinuousSMul G X₂₃]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] [Nontrivial H₁₂]
  [NormedAddCommGroup H₂₃] [InnerProductSpace ℂ H₂₃] [CompleteSpace H₂₃] [Nontrivial H₂₃]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace P₁₂] [MulAction G P₁₂]
  [TopologicalSpace P₂₃] [MulAction G P₂₃] [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₃ : CompactOperatorBundle G X₃ H₃ P₃} {τ₁₂ : CompactOperatorBundle G X₁₂ H₁₂ P₁₂}
  {τ₂₃ : CompactOperatorBundle G X₂₃ H₂₃ P₂₃} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X₁₂} {g : EquivariantMap G (X₁₂ × X₃) X}
  {f' : EquivariantMap G (X₂ × X₃) X₂₃} {g' : EquivariantMap G (X₁ × X₂₃) X}

/-- Two bracketings by pairings **agree**: their products of triples of frames and their maps of
the operators of the three factors do. -/
structure IsAssociated (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (μ' : Pairing τ₂ τ₃ τ₂₃ f') (ν' : Pairing τ₁ τ₂₃ τ g') : Prop where
  /-- The products of frames agree. -/
  frame_eq : ∀ p q r, ν.frame (μ.frame p q) r = ν'.frame p (μ'.frame q r)
  /-- The operators of the first factor agree. -/
  left_eq : ∀ T, ν.left (μ.left T) = ν'.left T
  /-- The operators of the second factor agree. -/
  middle_eq : ∀ T, ν.left (μ.right T) = ν'.right (μ'.left T)
  /-- The operators of the third factor agree. -/
  right_eq : ∀ T, ν.right T = ν'.right (μ'.right T)

/-- A section is zero if it is zero on products of frames. -/
theorem eq_zero_of_frame (μ : Pairing τ₁ τ₂ τ₁₂ f) (hf : Function.Surjective f.1)
    (s : τ₁₂.sectionAlgebra) (h : ∀ i : P₁ × P₂, s.1 (μ.frame i.1 i.2) = 0) : s = 0 :=
  μ.section_ext hf fun p q => h (p, q)

/-- A section is zero if it is zero on products of triples of frames. -/
theorem eq_zero_of_frame_frame (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (hf : Function.Surjective f.1) (hg : Function.Surjective g.1) (s : τ.sectionAlgebra)
    (h : ∀ p q r, s.1 (ν.frame (μ.frame p q) r) = 0) : s = 0 := by
  refine ν.section_ext hg fun t r => ?_
  obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf t
  obtain ⟨w, -, hw⟩ := ν.frame_act_left (μ.frame p q) r u
  rw [hw, s.2.2.2.1, h]
  simp

/-- A section is zero if it is zero on products of triples of frames bracketed to the right. -/
theorem eq_zero_of_frame_frame' (μ' : Pairing τ₂ τ₃ τ₂₃ f') (ν' : Pairing τ₁ τ₂₃ τ g')
    (hf : Function.Surjective f'.1) (hg : Function.Surjective g'.1) (s : τ.sectionAlgebra)
    (h : ∀ p q r, s.1 (ν'.frame p (μ'.frame q r)) = 0) : s = 0 := by
  refine ν'.section_ext hg fun p t => ?_
  obtain ⟨q, r, u, rfl⟩ := μ'.exists_act_frame_eq hf t
  obtain ⟨w, -, hw⟩ := ν'.frame_act_right p (μ'.frame q r) u
  rw [hw, s.2.2.2.1, h]
  simp

section

variable (H P₁ P₂ P₃)

/-- The families in which triple products are compared. -/
abbrev TripleFaces : Type _ :=
  FrameFaces (H →L[ℂ] H) P₁ P₂ P₃

end

variable (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g) (μ' : Pairing τ₂ τ₃ τ₂₃ f')
  (ν' : Pairing τ₁ τ₂₃ τ g')

/-- The first factor in the families on triples. -/
def firstFaces : Unitization ℂ τ₁.sectionAlgebra →ₐ[ℂ] TripleFaces H P₁ P₂ P₃ :=
  secFaces τ₁ (ν.left.comp μ.left) fun a _ _ => a

/-- The second factor in the families on triples. -/
def middleFaces : Unitization ℂ τ₂.sectionAlgebra →ₐ[ℂ] TripleFaces H P₁ P₂ P₃ :=
  secFaces τ₂ (ν.left.comp μ.right) fun _ b _ => b

/-- The third factor in the families on triples. -/
def lastFaces : Unitization ℂ τ₃.sectionAlgebra →ₐ[ℂ] TripleFaces H P₁ P₂ P₃ :=
  secFaces τ₃ ν.right fun _ _ d => d

/-- The target in the families on triples. -/
def tripleFaces : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] TripleFaces H P₁ P₂ P₃ :=
  secFaces τ (AlgHom.id ℂ _) fun a b d => Option.map₂ ν.frame (Option.map₂ μ.frame a b) d

/-- The products of frames as index maps commute with translations. -/
theorem map₂_frame_smul (μ : Pairing τ₁ τ₂ τ₁₂ f) (k : G) (a : Option P₁) (b : Option P₂) :
    (Option.map₂ μ.frame a b).map (k • ·) =
      Option.map₂ μ.frame (a.map (k • ·)) (b.map (k • ·)) := by
  cases a <;> cases b <;> simp [μ.frame_smul]

/-- The target embeds in the families. -/
theorem tripleFaces_injective (hf : Function.Surjective f.1) (hg : Function.Surjective g.1) :
    Function.Injective (tripleFaces μ ν) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h₀ : x.fst = 0 := congrArg Prod.fst hx
  refine Unitization.ext h₀ (eq_zero_of_frame_frame μ ν hf hg _ fun p q r => ?_)
  have h := congrFun (congrFun (congrFun (congrArg Prod.snd hx) (some p)) (some q)) (some r)
  simpa [tripleFaces, secFaces, faceEval_some, h₀] using h

/-- The product of three sections without scalar part is in the image of the target. -/
theorem triple_mul_mem_range (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    (x : Unitization ℂ τ₁.sectionAlgebra) (y : Unitization ℂ τ₂.sectionAlgebra)
    (w : Unitization ℂ τ₃.sectionAlgebra) :
    (firstFaces μ ν x - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) x.fst) *
        (middleFaces μ ν y - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) y.fst) *
        (lastFaces ν w - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) w.fst) ∈
      Subalgebra.toSubmodule (tripleFaces μ ν).range := by
  obtain ⟨s, hs⟩ := μ.exists_section_left_mul_right hf x.snd y.snd
  obtain ⟨t, ht⟩ := ν.exists_section_left_mul_right hg s w.snd
  refine ⟨(t : Unitization ℂ τ.sectionAlgebra), Prod.ext (by
    simp [tripleFaces, firstFaces, middleFaces, lastFaces, secFaces])
    (funext fun a => funext fun b => funext fun d => ?_)⟩
  change (tripleFaces μ ν (t : Unitization ℂ τ.sectionAlgebra)).2 a b d =
    (firstFaces μ ν x - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) x.fst).2 a b d *
      (middleFaces μ ν y - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) y.fst).2 a b d *
      (lastFaces ν w - algebraMap ℂ (TripleFaces H P₁ P₂ P₃) w.fst).2 a b d
  rw [firstFaces, middleFaces, lastFaces, secFaces_sub, secFaces_sub, secFaces_sub]
  cases a <;> cases b <;> cases d <;>
    simp [tripleFaces, secFaces, faceEval_none, faceEval_some, ht, hs, map_mul]

variable {μ ν μ' ν'}

omit [TopologicalSpace G] in
/-- The value at a point of the first face of an element on which the first face is scalar. -/
theorem apply_none_first {V : Type*} [Ring V] [Algebra ℂ V] {Q₁ Q₂ Q₃ : Type*}
    [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃] {x : FrameFaces V Q₁ Q₂ Q₃}
    (hx : x ∈ scalarFace (FrameFaces.face₁ V)) (b : Option Q₂) (d : Option Q₃) :
    x.2 none b d = algebraMap ℂ V x.1 :=
  congrFun (congrFun (congrFun (congrArg Prod.snd ((FrameFaces.isFaceMap (G := G) V
    (FrameFaces.face₁ V) (by simp)).eq_algebraMap_aug hx)) none) b) d

omit [TopologicalSpace G] in
/-- The value at a point of the second face of an element on which the second face is scalar. -/
theorem apply_none_second {V : Type*} [Ring V] [Algebra ℂ V] {Q₁ Q₂ Q₃ : Type*}
    [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃] {x : FrameFaces V Q₁ Q₂ Q₃}
    (hx : x ∈ scalarFace (FrameFaces.face₂ V)) (a : Option Q₁) (d : Option Q₃) :
    x.2 a none d = algebraMap ℂ V x.1 :=
  congrFun (congrFun (congrFun (congrArg Prod.snd ((FrameFaces.isFaceMap (G := G) V
    (FrameFaces.face₂ V) (by simp)).eq_algebraMap_aug hx)) a) none) d

omit [TopologicalSpace G] in
/-- The value at a point of the third face of an element on which the third face is scalar. -/
theorem apply_none_third {V : Type*} [Ring V] [Algebra ℂ V] {Q₁ Q₂ Q₃ : Type*}
    [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃] {x : FrameFaces V Q₁ Q₂ Q₃}
    (hx : x ∈ scalarFace (FrameFaces.face₃ V)) (a : Option Q₁) (b : Option Q₂) :
    x.2 a b none = algebraMap ℂ V x.1 :=
  congrFun (congrFun (congrFun (congrArg Prod.snd ((FrameFaces.isFaceMap (G := G) V
    (FrameFaces.face₃ V) (by simp)).eq_algebraMap_aug hx)) a) b) none

section Step

variable {V Q₁ Q₂ Q₃ : Type*} [Ring V] [Algebra ℂ V] [MulAction G Q₁] [MulAction G Q₂]
  [MulAction G Q₃]

omit [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃] in
/-- In families, the elements of the algebra of the two factors that are scalar on both faces come
from the target. -/
theorem inf_faceKernel_le_range (μ : Pairing τ₁ τ₂ τ₁₂ f) (hf : IsHomeomorph f.1)
    {L : (H₁₂ →L[ℂ] H₁₂) →ₐ[ℂ] V} (hL : Function.Injective L)
    {i : Option Q₁ → Option Q₂ → Option Q₃ → Option P₁}
    {j : Option Q₁ → Option Q₂ → Option Q₃ → Option P₂}
    (l : List (FrameFaces V Q₁ Q₂ Q₃ →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃))
    (h₁ : ∀ p, ∃ a b d, i a b d = some p ∧ j a b d = none ∧
      ∀ x ∈ faceKernel l, x.2 a b d = algebraMap ℂ V x.1)
    (h₂ : ∀ q, ∃ a b d, i a b d = none ∧ j a b d = some q ∧
      ∀ x ∈ faceKernel l, x.2 a b d = algebraMap ℂ V x.1) :
    ((secFaces τ₁ (L.comp μ.left) i).range ⊔ (secFaces τ₂ (L.comp μ.right) j).range) ⊓
        faceKernel l ≤
      (secFaces τ₁₂ L fun a b d => Option.map₂ μ.frame (i a b d) (j a b d)).range := by
  rintro k ⟨hk, hkl⟩
  have hle : (secFaces τ₁ (L.comp μ.left) i).range ⊔ (secFaces τ₂ (L.comp μ.right) j).range ≤
      (μ.pairFaces L i j).range :=
    sup_le (by rintro _ ⟨x, rfl⟩; exact ⟨_, μ.pairFaces_left x⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨_, μ.pairFaces_right x⟩)
  obtain ⟨r, rfl⟩ := hle hk
  have hv : ∀ {a b d}, (μ.pairFaces L i j r).2 a b d = algebraMap ℂ V r.1.1.fst →
      μ.evalPair (i a b d) (j a b d) r.1 = algebraMap ℂ (H₁₂ →L[ℂ] H₁₂) r.1.1.fst :=
    fun h => hL (h.trans (L.commutes _).symm)
  obtain ⟨x, rfl⟩ := μ.exists_targetMap_eq_of_evalPair hf id id
    (fun _ hs => Subtype.ext (funext hs)) (fun _ hs => Subtype.ext (funext hs)) (r := r) rfl
    (fun p => by
      obtain ⟨a, b, d, ha, hb, h⟩ := h₁ p
      exact ha ▸ hb ▸ hv (h _ hkl))
    fun q => by
      obtain ⟨a, b, d, ha, hb, h⟩ := h₂ q
      exact ha ▸ hb ▸ hv (h _ hkl)
  exact ⟨x, (μ.pairFaces_target x).symm⟩

omit [MulAction G Q₁] [MulAction G Q₂] [MulAction G Q₃] in
/-- The target embeds in families when the algebra of products does. -/
theorem injective_of_pairFaces (μ : Pairing τ₁ τ₂ τ₁₂ f) {L : (H₁₂ →L[ℂ] H₁₂) →ₐ[ℂ] V}
    {i : Option Q₁ → Option Q₂ → Option Q₃ → Option P₁}
    {j : Option Q₁ → Option Q₂ → Option Q₃ → Option P₂}
    (hinj : Function.Injective (μ.pairFaces L i j)) (hsurj : Function.Surjective f.1)
    {w : Unitization ℂ τ₁₂.sectionAlgebra →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃}
    (hw : ∀ x, μ.pairFaces L i j (μ.targetMap x) = w x) : Function.Injective w := fun a a' h =>
  μ.injective_targetMap hsurj (hinj ((hw a).trans (h.trans (hw a').symm)))

/-- **One step of a bracketing**: a class on a subalgebra of families that is the product of two
classes in the algebra of products and in the families. -/
theorem exists_class_isProduct (μ : Pairing τ₁ τ₂ τ₁₂ f) {L : (H₁₂ →L[ℂ] H₁₂) →ₐ[ℂ] V}
    {i : Option Q₁ → Option Q₂ → Option Q₃ → Option P₁}
    {j : Option Q₁ → Option Q₂ → Option Q₃ → Option P₂}
    (hinj : Function.Injective (μ.pairFaces L i j))
    (hi : ∀ (k : G) a b d,
      (i a b d).map (k • ·) = i (a.map (k • ·)) (b.map (k • ·)) (d.map (k • ·)))
    (hj : ∀ (k : G) a b d,
      (j a b d).map (k • ·) = j (a.map (k • ·)) (b.map (k • ·)) (d.map (k • ·)))
    {w : Unitization ℂ τ₁₂.sectionAlgebra →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃}
    (hw : ∀ x, μ.pairFaces L i j (μ.targetMap x) = w x) (hwi : Function.Injective w)
    (hwσ : ∀ k a, w (τ₁₂.action k a) = FrameFaces.translate V k (w a))
    {l : List (FrameFaces V Q₁ Q₂ Q₃ →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃)}
    (hl : ∀ e ∈ l, IsFaceMap (FrameFaces.translate (G := G) V)
      (AlgHom.fst ℂ ℂ (Option Q₁ → Option Q₂ → Option Q₃ → V)) e)
    (hcomm : ∀ e ∈ l, ∀ e' ∈ l, ∀ x, e (e' x) = e' (e x))
    {A B : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]
    {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {fA : A →ₐ[ℂ] Unitization ℂ τ₁.sectionAlgebra}
    (hfA : ∀ k a, fA (α k a) = τ₁.action k (fA a))
    {fB : B →ₐ[ℂ] Unitization ℂ τ₂.sectionAlgebra}
    (hfB : ∀ k b, fB (β k b) = τ₂.action k (fB b))
    {u : A →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃} {v : B →ₐ[ℂ] FrameFaces V Q₁ Q₂ Q₃}
    (hu : ∀ a, secFaces τ₁ (L.comp μ.left) i (fA a) = u a)
    (hv : ∀ b, secFaces τ₂ (L.comp μ.right) j (fB b) = v b)
    {ηA : A →ₐ[ℂ] ℂ} {ηB : B →ₐ[ℂ] ℂ}
    (hηA : ∀ k a, ηA (α k a) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηA a))
    (hηB : ∀ k b, ηB (β k b) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) k (ηB b))
    (hεu : ∀ a, (u a).1 = ηA a)
    (hface : ∀ e ∈ l,
      ((∀ a, e (u a) = algebraMap ℂ (FrameFaces V Q₁ Q₂ Q₃) (ηA a)) ∧ ∀ b, e (v b) = v b) ∨
      ((∀ a, e (u a) = u a) ∧ ∀ b, e (v b) = algebraMap ℂ (FrameFaces V Q₁ Q₂ Q₃) (ηB b)))
    {K : Subalgebra ℂ (FrameFaces V Q₁ Q₂ Q₃)}
    (hK : ∀ k, ∀ x ∈ K, FrameFaces.translate (G := G) V k x ∈ K)
    (hsub : (u.range ⊔ v.range) ⊓ faceKernel l ≤ K) (hKw : K ≤ w.range)
    {x₀ : equivariantK0 α} {y₀ : equivariantK0 β} (hx₀ : equivariantK0.map ηA hηA x₀ = 0)
    (hy₀ : equivariantK0.map ηB hηB y₀ = 0) {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} (hx : equivariantK0.map fA hfA x₀ = x)
    (hy : equivariantK0.map fB hfB y₀ = y) (hf : IsHomeomorph f.1)
    (hx' : τ₁.augmentation x = 0) (hy' : τ₂.augmentation y = 0) :
    ∃ z : equivariantK0 (subalgebraAction _ K hK),
      equivariantK0.map _ (aug_val_action (σ := FrameFaces.translate (G := G) V)
        (ε := AlgHom.fst ℂ ℂ (Option Q₁ → Option Q₂ → Option Q₃ → V)) hK fun _ _ => rfl) z = 0 ∧
      μ.IsProduct x y (equivariantK0.map _ (rangeInverse_action w hwi hwσ hKw hK) z) ∧
      ∀ (R : Subalgebra ℂ (FrameFaces V Q₁ Q₂ Q₃))
        (hR : ∀ k, ∀ x ∈ R, FrameFaces.translate (G := G) V k x ∈ R) (hKR : K ≤ R)
        (huR : ∀ a, u a ∈ R) (hvR : ∀ b, v b ∈ R)
        (hp : IsCommutingPair α β (FrameFaces.translate V) u v),
        equivariantK0.map _ (inclusion_action hK hR hKR) z =
          k0Product (isCommutingPair_codRestrict hp hR huR hvR) x₀ y₀ := by
  subst hx hy
  have hp : IsCommutingPair α β μ.productAction (μ.commutingMaps.left.comp fA)
      (μ.commutingMaps.right.comp fB) :=
    ⟨fun a b => μ.commutingMaps.commute _ _,
      fun k a => (congrArg μ.commutingMaps.left (hfA k a)).trans (μ.commutingMaps.left_comm k _),
      fun k b => (congrArg μ.commutingMaps.right (hfB k b)).trans (μ.commutingMaps.right_comm k _)⟩
  exact (exists_product_class (ε := AlgHom.fst ℂ ℂ (Option Q₁ → Option Q₂ → Option Q₃ → V))
    (fun _ _ => rfl) hl hcomm hηA hηB hεu hface (μ.pairFaces L i j) hinj
    (μ.pairFaces_action hi hj) hp (fun a => (μ.pairFaces_left _).trans (hu a))
    (fun b => (μ.pairFaces_right _).trans (hv b)) μ.targetMap_action hwi hwσ hw hK hsub hKw hx₀
    hy₀).imp fun z h => ⟨h.1, μ.isProduct_of_map_eq hf hx' hy' (h.2.1.trans
      ((k0Product_map μ.commutingMaps.isCommutingPair fA hfA fB hfB hp x₀ y₀).symm.trans
        (μ.commutingMaps.cross_eq_k0Product _ _).symm)), h.2.2⟩

end Step

section Factors

variable (μ ν)

/-- The first factor is scalar on the first face. -/
theorem face₁_firstFaces (x : Unitization ℂ τ₁.sectionAlgebra) :
    FrameFaces.face₁ (H →L[ℂ] H) (firstFaces (P₂ := P₂) (P₃ := P₃) μ ν x) =
      algebraMap ℂ (TripleFaces H P₁ P₂ P₃) x.fst :=
  (reindex_secFaces _ _ _ x).trans (secFaces_none x)

/-- The second factor is scalar on the second face. -/
theorem face₂_middleFaces (x : Unitization ℂ τ₂.sectionAlgebra) :
    FrameFaces.face₂ (H →L[ℂ] H) (middleFaces (P₁ := P₁) (P₃ := P₃) μ ν x) =
      algebraMap ℂ (TripleFaces H P₁ P₂ P₃) x.fst :=
  (reindex_secFaces _ _ _ x).trans (secFaces_none x)

omit [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂] in
/-- The third factor is scalar on the third face. -/
theorem face₃_lastFaces (x : Unitization ℂ τ₃.sectionAlgebra) :
    FrameFaces.face₃ (H →L[ℂ] H) (lastFaces (P₁ := P₁) (P₂ := P₂) ν x) =
      algebraMap ℂ (TripleFaces H P₁ P₂ P₃) x.fst :=
  (reindex_secFaces _ _ _ x).trans (secFaces_none x)

/-- The images of the first two factors commute. -/
theorem commute_first_middle (x : Unitization ℂ τ₁.sectionAlgebra)
    (y : Unitization ℂ τ₂.sectionAlgebra) :
    Commute (firstFaces (P₂ := P₂) (P₃ := P₃) μ ν x) (middleFaces μ ν y) :=
  Prod.ext (mul_comm _ _) (funext fun _ => funext fun _ => funext fun _ =>
    ((μ.commute_left_right _ _).map ν.left).eq)

/-- The images of the first and last factors commute. -/
theorem commute_first_last (x : Unitization ℂ τ₁.sectionAlgebra)
    (w : Unitization ℂ τ₃.sectionAlgebra) :
    Commute (firstFaces (P₂ := P₂) (P₃ := P₃) μ ν x) (lastFaces ν w) :=
  Prod.ext (mul_comm _ _) (funext fun _ => funext fun _ => funext fun _ =>
    (ν.commute_left_right _ _).eq)

/-- The images of the last two factors commute. -/
theorem commute_middle_last (y : Unitization ℂ τ₂.sectionAlgebra)
    (w : Unitization ℂ τ₃.sectionAlgebra) :
    Commute (middleFaces (P₁ := P₁) (P₃ := P₃) μ ν y) (lastFaces ν w) :=
  Prod.ext (mul_comm _ _) (funext fun _ => funext fun _ => funext fun _ =>
    (ν.commute_left_right _ _).eq)

/-- The first two factors as a commuting pair. -/
theorem isCommutingPair_first_middle :
    IsCommutingPair τ₁.action τ₂.action (FrameFaces.translate (H →L[ℂ] H))
      (firstFaces (P₂ := P₂) (P₃ := P₃) μ ν) (middleFaces μ ν) :=
  ⟨commute_first_middle μ ν, secFaces_action fun _ _ _ _ => rfl,
    secFaces_action fun _ _ _ _ => rfl⟩

/-- The last two factors as a commuting pair. -/
theorem isCommutingPair_middle_last :
    IsCommutingPair τ₂.action τ₃.action (FrameFaces.translate (H →L[ℂ] H))
      (middleFaces (P₁ := P₁) (P₃ := P₃) μ ν) (lastFaces ν) :=
  ⟨commute_middle_last μ ν, secFaces_action fun _ _ _ _ => rfl,
    secFaces_action fun _ _ _ _ => rfl⟩

/-- The algebra that the three factors generate in the families. -/
def tripleAlgebra : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃) :=
  (firstFaces μ ν).range ⊔ (middleFaces μ ν).range ⊔ (lastFaces ν).range

/-- The algebra of the first two factors is in that of the three. -/
theorem first_middle_le :
    (firstFaces μ ν).range ⊔ (middleFaces μ ν).range ≤
      (tripleAlgebra μ ν : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃)) :=
  le_sup_left

/-- The algebra of the last two factors is in that of the three. -/
theorem middle_last_le :
    (middleFaces μ ν).range ⊔ (lastFaces ν).range ≤
      (tripleAlgebra μ ν : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃)) :=
  sup_le_sup_right le_sup_right _

/-- The algebra of the three factors is kept by a map that keeps the three images in it. -/
theorem map_mem_tripleAlgebra (Φ : TripleFaces H P₁ P₂ P₃ →ₐ[ℂ] TripleFaces H P₁ P₂ P₃)
    (h₁ : ∀ x, Φ (firstFaces μ ν x) ∈ tripleAlgebra μ ν)
    (h₂ : ∀ x, Φ (middleFaces μ ν x) ∈ tripleAlgebra μ ν)
    (h₃ : ∀ x, Φ (lastFaces ν x) ∈ tripleAlgebra μ ν) :
    ∀ x ∈ tripleAlgebra μ ν, Φ x ∈ tripleAlgebra μ ν := fun _ hx =>
  (sup_le (sup_le (by rintro _ ⟨x, rfl⟩; exact h₁ x) (by rintro _ ⟨x, rfl⟩; exact h₂ x))
    (by rintro _ ⟨x, rfl⟩; exact h₃ x) : tripleAlgebra μ ν ≤ (tripleAlgebra μ ν).comap Φ) hx

/-- The first factor is in the algebra of the three. -/
theorem firstFaces_mem (x : Unitization ℂ τ₁.sectionAlgebra) :
    firstFaces (P₂ := P₂) (P₃ := P₃) μ ν x ∈ tripleAlgebra μ ν :=
  first_middle_le μ ν (le_sup_left (b := (middleFaces μ ν).range) ⟨x, rfl⟩)

/-- The second factor is in the algebra of the three. -/
theorem middleFaces_mem (x : Unitization ℂ τ₂.sectionAlgebra) :
    middleFaces (P₁ := P₁) (P₃ := P₃) μ ν x ∈ tripleAlgebra μ ν :=
  first_middle_le μ ν (le_sup_right (a := (firstFaces μ ν).range) ⟨x, rfl⟩)

/-- The third factor is in the algebra of the three. -/
theorem lastFaces_mem (x : Unitization ℂ τ₃.sectionAlgebra) :
    lastFaces (P₁ := P₁) (P₂ := P₂) ν x ∈ tripleAlgebra μ ν :=
  middle_last_le μ ν (le_sup_right (a := (middleFaces μ ν).range) ⟨x, rfl⟩)

/-- The algebra of the three factors is invariant. -/
theorem translate_mem_tripleAlgebra (k : G) :
    ∀ x ∈ tripleAlgebra μ ν, FrameFaces.translate (H →L[ℂ] H) k x ∈ tripleAlgebra μ ν :=
  map_mem_tripleAlgebra μ ν _
    (fun x => (isCommutingPair_first_middle μ ν).equivariant_left k x ▸ firstFaces_mem μ ν _)
    (fun y => (isCommutingPair_first_middle μ ν).equivariant_right k y ▸ middleFaces_mem μ ν _)
    fun w => (isCommutingPair_middle_last μ ν).equivariant_right k w ▸ lastFaces_mem μ ν _

/-- The faces keep the algebra of the three factors. -/
theorem face_mem_tripleAlgebra :
    ∀ e ∈ [FrameFaces.face₁ (H →L[ℂ] H), FrameFaces.face₂ (H →L[ℂ] H),
      FrameFaces.face₃ (H →L[ℂ] H)], ∀ x ∈ tripleAlgebra μ ν, e x ∈ tripleAlgebra μ ν := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl)
  · exact map_mem_tripleAlgebra μ ν _
      (fun x => by rw [face₁_firstFaces]; exact Subalgebra.algebraMap_mem _ _)
      (middleFaces_mem μ ν) (lastFaces_mem μ ν)
  · exact map_mem_tripleAlgebra μ ν _ (firstFaces_mem μ ν)
      (fun y => by rw [face₂_middleFaces]; exact Subalgebra.algebraMap_mem _ _)
      (lastFaces_mem μ ν)
  · exact map_mem_tripleAlgebra μ ν _ (firstFaces_mem μ ν) (middleFaces_mem μ ν)
      fun w => by rw [face₃_lastFaces]; exact Subalgebra.algebraMap_mem _ _

/-- On the algebra of the three factors, scalar values on all faces come from the target. -/
theorem tripleAlgebra_inf_le_range (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1) :
    tripleAlgebra μ ν ⊓ faceKernel [FrameFaces.face₁ (H →L[ℂ] H), FrameFaces.face₂ (H →L[ℂ] H),
      FrameFaces.face₃ (H →L[ℂ] H)] ≤ (tripleFaces μ ν).range := fun k hk => by
  have hall := FrameFaces.isFaceMap (G := G) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (H →L[ℂ] H)
  have hd := sub_algebraMap_mem_of_mem_faceKernel (firstFaces μ ν) (middleFaces μ ν) (lastFaces ν)
    (Unitization.fstHom ℂ _) (Unitization.fstHom ℂ _) (Unitization.fstHom ℂ _)
    (commute_first_middle μ ν) (commute_first_last μ ν) (commute_middle_last μ ν)
    (hall _ (by simp)) (hall _ (by simp)) (hall _ (by simp)) (face₁_firstFaces μ ν)
    (fun _ => rfl) (fun _ => rfl) (face₂_middleFaces μ ν) (fun _ => rfl) (face₃_lastFaces ν)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (Subalgebra.toSubmodule (tripleFaces μ ν).range) (triple_mul_mem_range μ ν hf hg) hk
  have h' := (tripleFaces μ ν).range.add_mem hd ((tripleFaces μ ν).range.algebraMap_mem k.1)
  simpa using h'

end Factors

section Classes

/-- The first bracket embeds in the families. -/
theorem injective_pairFaces_first (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (hf : IsHomeomorph f.1) :
    Function.Injective (μ.pairFaces (Q₁ := P₁) (Q₂ := P₂) (Q₃ := P₃) ν.left
      (fun a _ _ => a) fun _ b _ => b) :=
  μ.pairFaces_injective hf ν.left_injective id id (fun _ hs => Subtype.ext (funext hs))
    (fun _ hs => Subtype.ext (funext hs)) (fun _ hs => μ.section_ext hf.surjective hs)
    (fun p => ⟨some p, none, none, rfl, rfl⟩) (fun q => ⟨none, some q, none, rfl, rfl⟩)
    fun p q => ⟨some p, some q, none, rfl, rfl⟩

/-- The second bracket embeds in the families. -/
theorem injective_pairFaces_last (μ' : Pairing τ₂ τ₃ τ₂₃ f') (ν' : Pairing τ₁ τ₂₃ τ g')
    (hf : IsHomeomorph f'.1) :
    Function.Injective (μ'.pairFaces (Q₁ := P₁) (Q₂ := P₂) (Q₃ := P₃) ν'.right
      (fun _ b _ => b) fun _ _ d => d) :=
  μ'.pairFaces_injective hf ν'.right_injective id id (fun _ hs => Subtype.ext (funext hs))
    (fun _ hs => Subtype.ext (funext hs)) (fun _ hs => μ'.section_ext hf.surjective hs)
    (fun p => ⟨none, some p, none, rfl, rfl⟩) (fun q => ⟨none, none, some q, rfl, rfl⟩)
    fun p q => ⟨none, some p, some q, rfl, rfl⟩

/-- The bracketing to the left embeds in the families. -/
theorem injective_pairFaces_outer (μ : Pairing τ₁ τ₂ τ₁₂ f) (ν : Pairing τ₁₂ τ₃ τ g)
    (hf : Function.Surjective f.1) (hg : IsHomeomorph g.1) :
    Function.Injective (ν.pairFaces (Q₁ := P₁) (Q₂ := P₂) (Q₃ := P₃) (AlgHom.id ℂ _)
      (fun a b _ => Option.map₂ μ.frame a b) fun _ _ d => d) :=
  ν.pairFaces_injective hg Function.injective_id (fun i : P₁ × P₂ => μ.frame i.1 i.2) id
    (μ.eq_zero_of_frame hf) (fun _ hs => Subtype.ext (funext hs))
    (fun s hs => μ.eq_zero_of_frame_frame ν hf hg.surjective s fun p q => hs (p, q))
    (fun i => ⟨some i.1, some i.2, none, rfl, rfl⟩) (fun r => ⟨none, none, some r, rfl, rfl⟩)
    fun i r => ⟨some i.1, some i.2, some r, rfl, rfl⟩

/-- The bracketing to the right embeds in the families. -/
theorem injective_pairFaces_outer' (μ' : Pairing τ₂ τ₃ τ₂₃ f') (ν' : Pairing τ₁ τ₂₃ τ g')
    (hf : Function.Surjective f'.1) (hg : IsHomeomorph g'.1) :
    Function.Injective (ν'.pairFaces (Q₁ := P₁) (Q₂ := P₂) (Q₃ := P₃) (AlgHom.id ℂ _)
      (fun a _ _ => a) fun _ b d => Option.map₂ μ'.frame b d) :=
  ν'.pairFaces_injective hg Function.injective_id id (fun i : P₂ × P₃ => μ'.frame i.1 i.2)
    (fun _ hs => Subtype.ext (funext hs)) (μ'.eq_zero_of_frame hf)
    (fun s hs => eq_zero_of_frame_frame' μ' ν' hf hg.surjective s fun p q r => hs p (q, r))
    (fun p => ⟨some p, none, none, rfl, rfl⟩) (fun i => ⟨none, some i.1, some i.2, rfl, rfl⟩)
    fun p i => ⟨some p, some i.1, some i.2, rfl, rfl⟩

end Classes

section Brackets

variable (μ ν)

/-- The scalar values of the two faces of the first bracket, in the algebra of its factors. -/
def firstKernel : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃) :=
  ((firstFaces μ ν).range ⊔ (middleFaces μ ν).range) ⊓
    faceKernel [FrameFaces.face₁ (H →L[ℂ] H), FrameFaces.face₂ (H →L[ℂ] H)]

/-- The scalar values of the two faces of the second bracket, in the algebra of its factors. -/
def lastKernel : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃) :=
  ((middleFaces μ ν).range ⊔ (lastFaces ν).range) ⊓
    faceKernel [FrameFaces.face₂ (H →L[ℂ] H), FrameFaces.face₃ (H →L[ℂ] H)]

/-- The scalar values of the three faces, in the algebra of the three factors. -/
abbrev tripleKernel : Subalgebra ℂ (TripleFaces H P₁ P₂ P₃) :=
  tripleAlgebra μ ν ⊓ faceKernel [FrameFaces.face₁ (H →L[ℂ] H), FrameFaces.face₂ (H →L[ℂ] H),
    FrameFaces.face₃ (H →L[ℂ] H)]

/-- The kernel of the first bracket is invariant. -/
theorem translate_mem_firstKernel (k : G) :
    ∀ x ∈ firstKernel (P₃ := P₃) μ ν,
      FrameFaces.translate (H →L[ℂ] H) k x ∈ firstKernel μ ν :=
  inf_faceKernel_mem (action_mem_sup_range (isCommutingPair_first_middle μ ν))
    (fun e he => FrameFaces.isFaceMap (H →L[ℂ] H) e (by revert e; simp)) k

/-- The kernel of the second bracket is invariant. -/
theorem translate_mem_lastKernel (k : G) :
    ∀ x ∈ lastKernel (P₁ := P₁) μ ν,
      FrameFaces.translate (H →L[ℂ] H) k x ∈ lastKernel μ ν :=
  inf_faceKernel_mem (action_mem_sup_range (isCommutingPair_middle_last μ ν))
    (fun e he => FrameFaces.isFaceMap (H →L[ℂ] H) e (by revert e; simp)) k

/-- The kernel of the three factors is invariant. -/
theorem translate_mem_tripleKernel (k : G) :
    ∀ x ∈ tripleKernel μ ν, FrameFaces.translate (H →L[ℂ] H) k x ∈ tripleKernel μ ν :=
  inf_faceKernel_mem (translate_mem_tripleAlgebra μ ν) (FrameFaces.isFaceMap _) k

/-- The third face fixes the first bracket. -/
theorem face₃_fix (x : TripleFaces H P₁ P₂ P₃) (hx : x ∈ firstKernel μ ν) :
    FrameFaces.face₃ (H →L[ℂ] H) x = x :=
  (sup_le (by rintro _ ⟨s, rfl⟩; rfl) (by rintro _ ⟨s, rfl⟩; rfl) :
    (firstFaces μ ν).range ⊔ (middleFaces μ ν).range ≤
      AlgHom.equalizer (FrameFaces.face₃ (H →L[ℂ] H)) (AlgHom.id ℂ _)) hx.1

/-- The first face fixes the second bracket. -/
theorem face₁_fix (x : TripleFaces H P₁ P₂ P₃) (hx : x ∈ lastKernel μ ν) :
    FrameFaces.face₁ (H →L[ℂ] H) x = x :=
  (sup_le (by rintro _ ⟨s, rfl⟩; rfl) (by rintro _ ⟨s, rfl⟩; rfl) :
    (middleFaces μ ν).range ⊔ (lastFaces ν).range ≤
      AlgHom.equalizer (FrameFaces.face₁ (H →L[ℂ] H)) (AlgHom.id ℂ _)) hx.1

/-- The kernel of the first bracket and the last factor commute. -/
theorem isCommutingPair_firstKernel :
    IsCommutingPair (subalgebraAction _ _ (translate_mem_firstKernel (G := G) (P₃ := P₃) μ ν))
      τ₃.action (FrameFaces.translate (H →L[ℂ] H)) (Subalgebra.val _) (lastFaces ν) :=
  ⟨fun k d => ((sup_le (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_last μ ν t d).eq.symm)
      (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_middle_last μ ν t d).eq.symm) :
      (firstFaces μ ν).range ⊔ (middleFaces μ ν).range ≤
        Subalgebra.centralizer ℂ {lastFaces ν d}) k.2.1 _ rfl).symm,
    fun _ _ => rfl, (isCommutingPair_middle_last μ ν).equivariant_right⟩

/-- The first factor and the kernel of the second bracket commute. -/
theorem isCommutingPair_lastKernel :
    IsCommutingPair τ₁.action
      (subalgebraAction _ _ (translate_mem_lastKernel (G := G) (P₁ := P₁) μ ν))
      (FrameFaces.translate (H →L[ℂ] H)) (firstFaces μ ν) (Subalgebra.val _) :=
  ⟨fun s k => (sup_le (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_middle μ ν s t).eq)
      (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_last μ ν s t).eq) :
      (middleFaces μ ν).range ⊔ (lastFaces ν).range ≤
        Subalgebra.centralizer ℂ {firstFaces μ ν s}) k.2.1 _ rfl,
    (isCommutingPair_first_middle μ ν).equivariant_left, fun _ _ => rfl⟩

/-- A class on the kernel of the first bracket has rank zero and gives the product. -/
def IsFirstClass (x : equivariantK0 τ₁.action) (y : equivariantK0 τ₂.action)
    (c : equivariantK0 (subalgebraAction _ _
      (translate_mem_firstKernel (G := G) (P₃ := P₃) μ ν))) : Prop :=
  equivariantK0.map _ (aug_val_action (σ := FrameFaces.translate (G := G) (H →L[ℂ] H))
    (ε := AlgHom.fst ℂ ℂ (Option P₁ → Option P₂ → Option P₃ → H →L[ℂ] H))
    (translate_mem_firstKernel μ ν) fun _ _ => rfl) c = 0 ∧
  equivariantK0.map _ (inclusion_action (translate_mem_firstKernel μ ν)
      (action_mem_sup_range (isCommutingPair_first_middle μ ν)) inf_le_left) c =
    k0Product (isCommutingPair_codRestrict (isCommutingPair_first_middle μ ν)
      (action_mem_sup_range (isCommutingPair_first_middle μ ν))
      (fun s => le_sup_left (b := (middleFaces μ ν).range) ⟨s, rfl⟩)
      fun s => le_sup_right (a := (firstFaces μ ν).range) ⟨s, rfl⟩) x y

/-- A class on the kernel of the second bracket has rank zero and gives the product. -/
def IsLastClass (y : equivariantK0 τ₂.action) (w : equivariantK0 τ₃.action)
    (c : equivariantK0 (subalgebraAction _ _
      (translate_mem_lastKernel (G := G) (P₁ := P₁) μ ν))) : Prop :=
  equivariantK0.map _ (aug_val_action (σ := FrameFaces.translate (G := G) (H →L[ℂ] H))
    (ε := AlgHom.fst ℂ ℂ (Option P₁ → Option P₂ → Option P₃ → H →L[ℂ] H))
    (translate_mem_lastKernel μ ν) fun _ _ => rfl) c = 0 ∧
  equivariantK0.map _ (inclusion_action (translate_mem_lastKernel μ ν)
      (action_mem_sup_range (isCommutingPair_middle_last μ ν)) inf_le_left) c =
    k0Product (isCommutingPair_codRestrict (isCommutingPair_middle_last μ ν)
      (action_mem_sup_range (isCommutingPair_middle_last μ ν))
      (fun s => le_sup_left (b := (lastFaces ν).range) ⟨s, rfl⟩)
      fun s => le_sup_right (a := (middleFaces μ ν).range) ⟨s, rfl⟩) y w

/-- The target commutes with translations as families. -/
theorem tripleFaces_action (k : G) (r : Unitization ℂ τ.sectionAlgebra) :
    tripleFaces μ ν (τ.action k r) =
      FrameFaces.translate (H →L[ℂ] H) k (tripleFaces μ ν r) :=
  secFaces_action (fun k a b d => by rw [map₂_frame_smul ν, map₂_frame_smul μ]) k r

/-- The first bracket as families commutes with translations. -/
theorem firstBracket_action (k : G) (r : Unitization ℂ τ₁₂.sectionAlgebra) :
    secFaces τ₁₂ ν.left (fun a b (_ : Option P₃) => Option.map₂ μ.frame a b) (τ₁₂.action k r) =
      FrameFaces.translate (H →L[ℂ] H) k
        (secFaces τ₁₂ ν.left (fun a b (_ : Option P₃) => Option.map₂ μ.frame a b) r) :=
  secFaces_action (fun k a b _ => map₂_frame_smul μ k a b) k r

variable (μ' : Pairing τ₂ τ₃ τ₂₃ f') (ν' : Pairing τ₁ τ₂₃ τ g')

/-- The second bracket as families commutes with translations. -/
theorem lastBracket_action (k : G) (r : Unitization ℂ τ₂₃.sectionAlgebra) :
    secFaces τ₂₃ ν'.right (fun (_ : Option P₁) b d => Option.map₂ μ'.frame b d)
        (τ₂₃.action k r) =
      FrameFaces.translate (H →L[ℂ] H) k
        (secFaces τ₂₃ ν'.right (fun (_ : Option P₁) b d => Option.map₂ μ'.frame b d) r) :=
  secFaces_action (fun k _ b d => map₂_frame_smul μ' k b d) k r

/-- The kernel of the first bracket lies in the first bracket. -/
theorem firstKernel_le_range (hf : IsHomeomorph f.1) :
    firstKernel (P₃ := P₃) μ ν ≤
      (secFaces τ₁₂ ν.left fun a b (_ : Option P₃) => Option.map₂ μ.frame a b).range :=
  μ.inf_faceKernel_le_range (L := ν.left) (i := fun a _ _ => a) (j := fun _ b _ => b)
    hf ν.left_injective _
    (fun p => ⟨some p, none, none, rfl, rfl, fun _ hs =>
      apply_none_second (G := G) (mem_faceKernel.1 hs (FrameFaces.face₂ _) (by simp)) _ _⟩)
    fun q => ⟨none, some q, none, rfl, rfl, fun _ hs =>
      apply_none_first (G := G) (mem_faceKernel.1 hs (FrameFaces.face₁ _) (by simp)) _ _⟩

variable {μ' ν'}

/-- The kernel of the second bracket lies in the second bracket. -/
theorem lastKernel_le_range (hc : IsAssociated μ ν μ' ν') (hf : IsHomeomorph f'.1) :
    lastKernel (P₁ := P₁) μ ν ≤
      (secFaces τ₂₃ ν'.right fun (_ : Option P₁) b d => Option.map₂ μ'.frame b d).range := by
  have hle := μ'.inf_faceKernel_le_range (L := ν'.right) (i := fun (_ : Option P₁) b _ => b)
    (j := fun _ _ d => d) hf ν'.right_injective
    [FrameFaces.face₂ (H →L[ℂ] H), FrameFaces.face₃ (H →L[ℂ] H)]
    (fun p => ⟨none, some p, none, rfl, rfl, fun _ hs =>
      apply_none_third (G := G) (mem_faceKernel.1 hs (FrameFaces.face₃ _) (by simp)) _ _⟩)
    (fun q => ⟨none, none, some q, rfl, rfl, fun _ hs =>
      apply_none_second (G := G) (mem_faceKernel.1 hs (FrameFaces.face₂ _) (by simp)) _ _⟩)
  rwa [show ν'.right.comp μ'.left = ν.left.comp μ.right from (AlgHom.ext hc.middle_eq).symm,
    show ν'.right.comp μ'.right = ν.right from (AlgHom.ext hc.right_eq).symm] at hle

variable {μ ν}

/-- **The class of the first bracket.** -/
theorem exists_isFirstClass (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {a : equivariantK0 τ₁₂.action} (hxy : μ.IsProduct x y a) :
    ∃ (hi : Function.Injective
        (secFaces τ₁₂ ν.left fun a b (_ : Option P₃) => Option.map₂ μ.frame a b))
      (z : equivariantK0 (subalgebraAction _ _
        (translate_mem_firstKernel (G := G) (P₃ := P₃) μ ν))),
      IsFirstClass μ ν x y z ∧
      equivariantK0.map _ (rangeInverse_action _ hi (firstBracket_action μ ν)
        (firstKernel_le_range μ ν hf) (translate_mem_firstKernel μ ν)) z = a := by
  have hψ := injective_pairFaces_first (P₃ := P₃) μ ν hf
  have hi := μ.injective_of_pairFaces hψ hf.surjective fun s => μ.pairFaces_target s
  have hsub : ∀ e ∈ [FrameFaces.face₁ (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (H →L[ℂ] H),
      FrameFaces.face₂ (H →L[ℂ] H)], e ∈ [FrameFaces.face₁ (H →L[ℂ] H),
        FrameFaces.face₂ (H →L[ℂ] H), FrameFaces.face₃ (H →L[ℂ] H)] := by simp
  obtain ⟨z, hz, hP, hU⟩ := μ.exists_class_isProduct hψ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun s => μ.pairFaces_target s) hi (firstBracket_action μ ν)
    (fun e he => FrameFaces.isFaceMap _ e (hsub e he))
    (fun e he e' he' => FrameFaces.commute _ e (hsub e he) e' (hsub e' he'))
    (fA := AlgHom.id ℂ _) (α := τ₁.action) (fun _ _ => rfl)
    (fB := AlgHom.id ℂ _) (β := τ₂.action) (fun _ _ => rfl)
    (u := firstFaces μ ν) (v := middleFaces μ ν) (fun _ => rfl) (fun _ => rfl)
    τ₁.fstHom_action τ₂.fstHom_action (fun _ => rfl)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl)
      · exact Or.inl ⟨face₁_firstFaces μ ν, fun _ => rfl⟩
      · exact Or.inr ⟨fun _ => rfl, face₂_middleFaces μ ν⟩)
    (translate_mem_firstKernel μ ν) le_rfl (firstKernel_le_range μ ν hf) hxy.augmentation_left
    hxy.augmentation_right (k0_map_id _ x) (k0_map_id _ y) hf hxy.augmentation_left
    hxy.augmentation_right
  exact ⟨hi, z, ⟨hz, hU _ (action_mem_sup_range (isCommutingPair_first_middle μ ν)) inf_le_left
    (fun s => le_sup_left (b := (middleFaces μ ν).range) ⟨s, rfl⟩)
    (fun s => le_sup_right (a := (firstFaces μ ν).range) ⟨s, rfl⟩)
    (isCommutingPair_first_middle μ ν)⟩, hP.unique hxy⟩

/-- **The class of the second bracket.** -/
theorem exists_isLastClass (hc : IsAssociated μ ν μ' ν') (hf : IsHomeomorph f'.1)
    {y : equivariantK0 τ₂.action} {w : equivariantK0 τ₃.action} {b : equivariantK0 τ₂₃.action}
    (hyw : μ'.IsProduct y w b) :
    ∃ (hi : Function.Injective
        (secFaces τ₂₃ ν'.right fun (_ : Option P₁) b d => Option.map₂ μ'.frame b d))
      (z : equivariantK0 (subalgebraAction _ _
        (translate_mem_lastKernel (G := G) (P₁ := P₁) μ ν))),
      IsLastClass μ ν y w z ∧
      equivariantK0.map _ (rangeInverse_action _ hi (lastBracket_action μ' ν')
        (lastKernel_le_range μ ν hc hf) (translate_mem_lastKernel μ ν)) z = b := by
  have hψ := injective_pairFaces_last (P₁ := P₁) μ' ν' hf
  have hi := μ'.injective_of_pairFaces hψ hf.surjective fun s => μ'.pairFaces_target s
  have hsub : ∀ e ∈ [FrameFaces.face₂ (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (H →L[ℂ] H),
      FrameFaces.face₃ (H →L[ℂ] H)], e ∈ [FrameFaces.face₁ (H →L[ℂ] H),
        FrameFaces.face₂ (H →L[ℂ] H), FrameFaces.face₃ (H →L[ℂ] H)] := by simp
  obtain ⟨z, hz, hP, hU⟩ := μ'.exists_class_isProduct hψ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun s => μ'.pairFaces_target s) hi (lastBracket_action μ' ν')
    (fun e he => FrameFaces.isFaceMap _ e (hsub e he))
    (fun e he e' he' => FrameFaces.commute _ e (hsub e he) e' (hsub e' he'))
    (fA := AlgHom.id ℂ _) (α := τ₂.action) (fun _ _ => rfl)
    (fB := AlgHom.id ℂ _) (β := τ₃.action) (fun _ _ => rfl)
    (u := middleFaces μ ν) (v := lastFaces ν)
    (fun s => congrArg (secFaces τ₂ · (fun _ b _ => b) s) (AlgHom.ext hc.middle_eq).symm)
    (fun s => congrArg (secFaces τ₃ · (fun _ _ d => d) s) (AlgHom.ext hc.right_eq).symm)
    τ₂.fstHom_action τ₃.fstHom_action (fun _ => rfl)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl)
      · exact Or.inl ⟨face₂_middleFaces μ ν, fun _ => rfl⟩
      · exact Or.inr ⟨fun _ => rfl, face₃_lastFaces ν⟩)
    (translate_mem_lastKernel μ ν) le_rfl (lastKernel_le_range μ ν hc hf) hyw.augmentation_left
    hyw.augmentation_right (k0_map_id _ y) (k0_map_id _ w) hf hyw.augmentation_left
    hyw.augmentation_right
  exact ⟨hi, z, ⟨hz, hU _ (action_mem_sup_range (isCommutingPair_middle_last μ ν)) inf_le_left
    (fun s => le_sup_left (b := (lastFaces ν).range) ⟨s, rfl⟩)
    (fun s => le_sup_right (a := (middleFaces μ ν).range) ⟨s, rfl⟩)
    (isCommutingPair_middle_last μ ν)⟩, hP.unique hyw⟩

/-- **The class of the bracketing to the left.** -/
theorem exists_class_left (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {w : equivariantK0 τ₃.action}
    {a : equivariantK0 τ₁₂.action} {z : equivariantK0 τ.action} (h : ν.IsProduct a w z)
    (hi : Function.Injective
      (secFaces τ₁₂ ν.left fun a b (_ : Option P₃) => Option.map₂ μ.frame a b))
    {c : equivariantK0 (subalgebraAction _ _
      (translate_mem_firstKernel (G := G) (P₃ := P₃) μ ν))} (hc₁ : IsFirstClass μ ν x y c)
    (ea : equivariantK0.map _ (rangeInverse_action _ hi (firstBracket_action μ ν)
      (firstKernel_le_range μ ν hf) (translate_mem_firstKernel μ ν)) c = a) :
    ∃ d : equivariantK0 (subalgebraAction _ _ (translate_mem_tripleKernel μ ν)),
      equivariantK0.map _ (aug_val_action (σ := FrameFaces.translate (G := G) (H →L[ℂ] H))
        (ε := AlgHom.fst ℂ ℂ (Option P₁ → Option P₂ → Option P₃ → H →L[ℂ] H))
        (translate_mem_tripleKernel μ ν) fun _ _ => rfl) d = 0 ∧
      equivariantK0.map _ (rangeInverse_action _ (tripleFaces_injective μ ν hf.surjective
        hg.surjective) (tripleFaces_action μ ν) (tripleAlgebra_inf_le_range μ ν hf hg)
        (translate_mem_tripleKernel μ ν)) d = z ∧
      equivariantK0.map _ (inclusion_action (translate_mem_tripleKernel μ ν)
          (translate_mem_tripleAlgebra μ ν) inf_le_left) d =
        k0Product (isCommutingPair_codRestrict (isCommutingPair_firstKernel μ ν)
          (translate_mem_tripleAlgebra μ ν) (fun k => first_middle_le μ ν k.2.1)
          (lastFaces_mem μ ν)) c w := by
  have hall := FrameFaces.isFaceMap (G := G) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (H →L[ℂ] H)
  obtain ⟨d, hd, hP, hU⟩ := ν.exists_class_isProduct
    (injective_pairFaces_outer μ ν hf.surjective hg)
    (fun k a b _ => map₂_frame_smul μ k a b) (fun _ _ _ _ => rfl)
    (w := tripleFaces μ ν) (fun s => ν.pairFaces_target s)
    (tripleFaces_injective μ ν hf.surjective hg.surjective) (tripleFaces_action μ ν) hall
    (FrameFaces.commute _)
    (rangeInverse_action _ hi (firstBracket_action μ ν) (firstKernel_le_range μ ν hf)
      (translate_mem_firstKernel μ ν))
    (fB := AlgHom.id ℂ _) (β := τ₃.action) (fun _ _ => rfl)
    (u := Subalgebra.val _) (v := lastFaces ν)
    (fun k => by rw [AlgHom.id_comp]; exact apply_rangeInverse _ _ _ _ k) (fun _ => rfl)
    (aug_val_action (translate_mem_firstKernel μ ν) fun _ _ => rfl) τ₃.fstHom_action
    (fun _ => rfl)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl | rfl)
      · exact Or.inl ⟨fun k => (hall _ (by simp)).eq_algebraMap_aug
          (mem_faceKernel.1 k.2.2 (FrameFaces.face₁ _) (by simp)), fun _ => rfl⟩
      · exact Or.inl ⟨fun k => (hall _ (by simp)).eq_algebraMap_aug
          (mem_faceKernel.1 k.2.2 (FrameFaces.face₂ _) (by simp)), fun _ => rfl⟩
      · exact Or.inr ⟨fun k => face₃_fix μ ν k.1 k.2, face₃_lastFaces ν⟩)
    (translate_mem_tripleKernel μ ν)
    (inf_le_inf_right _ (sup_le (by rintro _ ⟨s, rfl⟩; exact first_middle_le μ ν s.2.1)
      (le_sup_right.trans (middle_last_le μ ν))))
    (tripleAlgebra_inf_le_range μ ν hf hg) hc₁.1 h.augmentation_right ea (k0_map_id _ w) hg
    h.augmentation_left h.augmentation_right
  exact ⟨d, hd, hP.unique h,
    hU _ (translate_mem_tripleAlgebra μ ν) inf_le_left (fun k => first_middle_le μ ν k.2.1)
      (lastFaces_mem μ ν) (isCommutingPair_firstKernel μ ν)⟩

/-- **The class of the bracketing to the right.** -/
theorem exists_class_right (hc : IsAssociated μ ν μ' ν') (hf : IsHomeomorph f.1)
    (hg : IsHomeomorph g.1) (hf' : IsHomeomorph f'.1) (hg' : IsHomeomorph g'.1)
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {w : equivariantK0 τ₃.action}
    (hx : τ₁.augmentation x = 0) {b : equivariantK0 τ₂₃.action} (hb : τ₂₃.augmentation b = 0)
    (hi : Function.Injective
      (secFaces τ₂₃ ν'.right fun (_ : Option P₁) b d => Option.map₂ μ'.frame b d))
    {c : equivariantK0 (subalgebraAction _ _
      (translate_mem_lastKernel (G := G) (P₁ := P₁) μ ν))} (hc₁ : IsLastClass μ ν y w c)
    (eb : equivariantK0.map _ (rangeInverse_action _ hi (lastBracket_action μ' ν')
      (lastKernel_le_range μ ν hc hf') (translate_mem_lastKernel μ ν)) c = b) :
    ∃ d : equivariantK0 (subalgebraAction _ _ (translate_mem_tripleKernel μ ν)),
      equivariantK0.map _ (aug_val_action (σ := FrameFaces.translate (G := G) (H →L[ℂ] H))
        (ε := AlgHom.fst ℂ ℂ (Option P₁ → Option P₂ → Option P₃ → H →L[ℂ] H))
        (translate_mem_tripleKernel μ ν) fun _ _ => rfl) d = 0 ∧
      ν'.IsProduct x b (equivariantK0.map _ (rangeInverse_action _ (tripleFaces_injective μ ν
        hf.surjective hg.surjective) (tripleFaces_action μ ν)
        (tripleAlgebra_inf_le_range μ ν hf hg) (translate_mem_tripleKernel μ ν)) d) ∧
      equivariantK0.map _ (inclusion_action (translate_mem_tripleKernel μ ν)
          (translate_mem_tripleAlgebra μ ν) inf_le_left) d =
        k0Product (isCommutingPair_codRestrict (isCommutingPair_lastKernel μ ν)
          (translate_mem_tripleAlgebra μ ν) (firstFaces_mem μ ν)
          fun k => middle_last_le μ ν k.2.1) x c := by
  have hall := FrameFaces.isFaceMap (G := G) (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) (H →L[ℂ] H)
  have hk : (fun (a : Option P₁) (b : Option P₂) (d : Option P₃) =>
      Option.map₂ ν'.frame a (Option.map₂ μ'.frame b d)) =
      fun a b d => Option.map₂ ν.frame (Option.map₂ μ.frame a b) d := by
    funext a b d
    cases a <;> cases b <;> cases d <;> simp [hc.frame_eq]
  obtain ⟨d, hd, hP, hU⟩ := ν'.exists_class_isProduct
    (injective_pairFaces_outer' μ' ν' hf'.surjective hg')
    (fun _ _ _ _ => rfl) (fun k _ b d => map₂_frame_smul μ' k b d)
    (w := tripleFaces μ ν) (fun s => (ν'.pairFaces_target s).trans
      (congrArg (secFaces τ (AlgHom.id ℂ _) · s) hk))
    (tripleFaces_injective μ ν hf.surjective hg.surjective) (tripleFaces_action μ ν) hall
    (FrameFaces.commute _) (fA := AlgHom.id ℂ _) (α := τ₁.action) (fun _ _ => rfl)
    (rangeInverse_action _ hi (lastBracket_action μ' ν') (lastKernel_le_range μ ν hc hf')
      (translate_mem_lastKernel μ ν))
    (u := firstFaces μ ν) (v := Subalgebra.val _)
    (fun s => congrArg (secFaces τ₁ · (fun a _ _ => a) s)
      ((AlgHom.id_comp ν'.left).trans (AlgHom.ext hc.left_eq).symm))
    (fun k => by rw [AlgHom.id_comp]; exact apply_rangeInverse _ _ _ _ k)
    τ₁.fstHom_action (aug_val_action (translate_mem_lastKernel μ ν) fun _ _ => rfl)
    (fun _ => rfl)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl | rfl)
      · exact Or.inl ⟨face₁_firstFaces μ ν, fun k => face₁_fix μ ν k.1 k.2⟩
      · exact Or.inr ⟨fun _ => rfl, fun k => (hall _ (by simp)).eq_algebraMap_aug
          (mem_faceKernel.1 k.2.2 (FrameFaces.face₂ _) (by simp))⟩
      · exact Or.inr ⟨fun _ => rfl, fun k => (hall _ (by simp)).eq_algebraMap_aug
          (mem_faceKernel.1 k.2.2 (FrameFaces.face₃ _) (by simp))⟩)
    (translate_mem_tripleKernel μ ν)
    (inf_le_inf_right _ (sup_le (le_sup_left.trans (first_middle_le μ ν))
      (by rintro _ ⟨s, rfl⟩; exact middle_last_le μ ν s.2.1)))
    (tripleAlgebra_inf_le_range μ ν hf hg) hx hc₁.1 (k0_map_id _ x) eb hg' hx hb
  exact ⟨d, hd, hP, hU _ (translate_mem_tripleAlgebra μ ν) inf_le_left (firstFaces_mem μ ν)
    (fun k => middle_last_le μ ν k.2.1) (isCommutingPair_lastKernel μ ν)⟩

/-- The algebra of the first bracket and the last factor commute. -/
theorem isCommutingPair_first_middle_last :
    IsCommutingPair
      (subalgebraAction _ _ (action_mem_sup_range (isCommutingPair_first_middle (P₃ := P₃) μ ν)))
      τ₃.action (FrameFaces.translate (H →L[ℂ] H)) (Subalgebra.val _) (lastFaces ν) :=
  ⟨fun k d => ((sup_le (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_last μ ν t d).eq.symm)
      (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_middle_last μ ν t d).eq.symm) :
      (firstFaces μ ν).range ⊔ (middleFaces μ ν).range ≤
        Subalgebra.centralizer ℂ {lastFaces ν d}) k.2 _ rfl).symm,
    fun _ _ => rfl, (isCommutingPair_middle_last μ ν).equivariant_right⟩

/-- The first factor and the algebra of the second bracket commute. -/
theorem isCommutingPair_first_sup :
    IsCommutingPair τ₁.action
      (subalgebraAction _ _ (action_mem_sup_range (isCommutingPair_middle_last (P₁ := P₁) μ ν)))
      (FrameFaces.translate (H →L[ℂ] H)) (firstFaces μ ν) (Subalgebra.val _) :=
  ⟨fun s k => (sup_le (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_middle μ ν s t).eq)
      (by rintro _ ⟨t, rfl⟩ _ rfl; exact (commute_first_last μ ν s t).eq) :
      (middleFaces μ ν).range ⊔ (lastFaces ν).range ≤
        Subalgebra.centralizer ℂ {firstFaces μ ν s}) k.2 _ rfl,
    (isCommutingPair_first_middle μ ν).equivariant_left, fun _ _ => rfl⟩

end Brackets

/-- **Exterior products are associative.** -/
theorem IsProduct.assoc {μ : Pairing τ₁ τ₂ τ₁₂ f} {ν : Pairing τ₁₂ τ₃ τ g}
    {μ' : Pairing τ₂ τ₃ τ₂₃ f'} {ν' : Pairing τ₁ τ₂₃ τ g'} (hc : IsAssociated μ ν μ' ν')
    (hg' : IsHomeomorph g'.1) {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {w : equivariantK0 τ₃.action} {a : equivariantK0 τ₁₂.action} {b : equivariantK0 τ₂₃.action}
    {z : equivariantK0 τ.action} (hxy : μ.IsProduct x y a) (hyw : μ'.IsProduct y w b)
    (h : ν.IsProduct a w z) : ν'.IsProduct x b z := by
  have hf := hxy.isHomeomorph
  have hg := h.isHomeomorph
  have hf' := hyw.isHomeomorph
  obtain ⟨hi₁, c₁, hc₁, ea⟩ := exists_isFirstClass (ν := ν) hf hxy
  obtain ⟨hi₂, c₂, hc₂, eb⟩ := exists_isLastClass hc hf' hyw
  obtain ⟨d₁, hd₁, hz, e₁⟩ := exists_class_left hf hg h hi₁ hc₁ ea
  obtain ⟨d₂, hd₂, hP, e₂⟩ := exists_class_right hc hf hg hf' hg' hxy.augmentation_left
    hyw.augmentation_product hi₂ hc₂ eb
  have heq : d₁ = d₂ := eq_of_bracketings (K₁ := firstKernel μ ν) (K₂ := lastKernel μ ν)
    (fun _ _ => rfl) (FrameFaces.isFaceMap _) (FrameFaces.commute _)
    (translate_mem_tripleAlgebra μ ν) (face_mem_tripleAlgebra μ ν)
    (action_mem_sup_range (isCommutingPair_first_middle μ ν))
    (action_mem_sup_range (isCommutingPair_middle_last μ ν))
    (translate_mem_firstKernel μ ν) (translate_mem_lastKernel μ ν) (first_middle_le μ ν)
    (middle_last_le μ ν) inf_le_left inf_le_left
    (fun s => le_sup_left (b := (middleFaces μ ν).range) ⟨s, rfl⟩)
    (fun s => le_sup_right (a := (firstFaces μ ν).range) ⟨s, rfl⟩)
    (fun s => le_sup_left (b := (lastFaces ν).range) ⟨s, rfl⟩)
    (fun s => le_sup_right (a := (middleFaces μ ν).range) ⟨s, rfl⟩)
    (isCommutingPair_first_middle μ ν) (isCommutingPair_middle_last μ ν)
    isCommutingPair_first_sup isCommutingPair_first_middle_last
    (isCommutingPair_firstKernel μ ν) (isCommutingPair_lastKernel μ ν)
    hc₁.2 hc₂.2 hd₁ hd₂ e₁ e₂
  subst heq
  exact hz ▸ hP

end KTheory.CompactOperatorBundle.Pairing
