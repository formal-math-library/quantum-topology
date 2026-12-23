import Canon.Lemmas.DerivedGeometry.FibreProduct.VerticalTriangles
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses

/-!
# Vertical homotopies of maps to points over fields

In a left fibration over animated algebras, two maps to a point over a constant algebra that lie
over one edge and have one class are homotopic over the degenerate triangle of that edge.

## Main results

* `LanglandsSpectral.exists_triangle_of_edgeClass_eq`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section Faces

variable {X B : SSet.{u}} {q : X ⟶ B} (hq : leftFibrations q)
include hq

/-- The missing second face of a lifted tetrahedron. -/
theorem exists_face_one (f₀ f₂ f₃ : X _⦋2⦌) (Γ : B _⦋3⦌) (h₀₂ : X.δ 1 f₀ = X.δ 0 f₂)
    (h₀₃ : X.δ 2 f₀ = X.δ 0 f₃) (h₂₃ : X.δ 2 f₂ = X.δ 2 f₃) (b₀ : q.app _ f₀ = B.δ 0 Γ)
    (b₂ : q.app _ f₂ = B.δ 2 Γ) (b₃ : q.app _ f₃ = B.δ 3 Γ) :
    ∃ τ : X _⦋2⦌, q.app _ τ = B.δ 1 Γ ∧ X.δ 0 τ = X.δ 0 f₀ ∧ X.δ 1 τ = X.δ 1 f₂ ∧
      X.δ 2 τ = X.δ 1 f₃ := by
  obtain ⟨S, hS, hSf⟩ := hq.exists_lift_faces (n := 2) 1 (by decide)
    (fun j _ => ![f₀, f₀, f₂, f₃] j) Γ
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp
      · exact h₀₂
      · exact h₀₃
      · exact h₂₃)
    (fun j hj => by fin_cases j <;> simp at hj <;> simp [b₀, b₂, b₃])
  refine ⟨X.δ 1 S, (δ_naturality_apply q 1 S).trans (congrArg (B.δ 1) hS), ?_, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl S).trans
      (congrArg (X.δ 0) (hSf 0 (by decide)))
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl S).symm.trans
      (congrArg (X.δ 1) (hSf 2 (by decide)))
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) S).symm.trans
      (congrArg (X.δ 1) (hSf 3 (by decide)))

/-- The missing third face of a lifted tetrahedron. -/
theorem exists_face_two (f₀ f₁ f₃ : X _⦋2⦌) (Γ : B _⦋3⦌) (h₀₁ : X.δ 0 f₀ = X.δ 0 f₁)
    (h₀₃ : X.δ 2 f₀ = X.δ 0 f₃) (h₁₃ : X.δ 2 f₁ = X.δ 1 f₃) (b₀ : q.app _ f₀ = B.δ 0 Γ)
    (b₁ : q.app _ f₁ = B.δ 1 Γ) (b₃ : q.app _ f₃ = B.δ 3 Γ) :
    ∃ τ : X _⦋2⦌, q.app _ τ = B.δ 2 Γ ∧ X.δ 0 τ = X.δ 1 f₀ ∧ X.δ 1 τ = X.δ 1 f₁ ∧
      X.δ 2 τ = X.δ 2 f₃ := by
  obtain ⟨S, hS, hSf⟩ := hq.exists_lift_faces (n := 2) 2 (by decide)
    (fun j _ => ![f₀, f₁, f₀, f₃] j) Γ
    (isCompatible_symm _ fun j k hj hk hjk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp
      · exact h₀₁
      · exact h₀₃
      · exact h₁₃)
    (fun j hj => by fin_cases j <;> simp at hj <;> simp [b₀, b₁, b₃])
  refine ⟨X.δ 2 S, (δ_naturality_apply q 2 S).trans (congrArg (B.δ 2) hS), ?_, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) S).trans
      (congrArg (X.δ 1) (hSf 0 (by decide)))
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl S).trans
      (congrArg (X.δ 1) (hSf 1 (by decide)))
  · exact (δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl S).symm.trans
      (congrArg (X.δ 2) (hSf 3 (by decide)))

end Faces

variable {k : Type u} [Field k] [CharZero k] {X : SSet.{u + 1}} [Quasicategory X]
  {q : X ⟶ animatedAlgebras k} (hq : leftFibrations q)
include hq

/-- A loop over a degeneracy at a point over a discrete algebra fixing the class of a map is
homotopic to the constant one over degeneracies. -/
theorem exists_triangle_of_comp_eq_discrete {x z : X _⦋0⦌} {R : CommAlgCat.{u} k}
    (hz : q.app _ z = discreteVertex R) (f : Edge x z) (l : Edge z z)
    (hl : q.app _ l.edge = (animatedAlgebras k).σ 0 (q.app _ z))
    (h : edgeClass f ≫ edgeClass l = edgeClass f) :
    ∃ t : Edge.CompStruct l (Edge.id z) (Edge.id z),
      q.app _ t.simplex = (animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 (q.app _ z)) := by
  let s := altSlice.forget (SSet.const x : Δ[0] ⟶ X)
  obtain ⟨v, hv, hve⟩ := exists_slicePointEdge_eq f
  subst hv
  obtain rfl : slicePointEdge v = f := Edge.ext hve
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (slicePointEdge v) l (slicePointEdge v)).2 h
  obtain ⟨L, hL⟩ := exists_edge_of_compStruct_slicePointEdge c
  have hdeg : (animatedAlgebras k).σ 0 (discreteVertex R) = (discreteEdge (𝟙 R)).edge :=
    ((σ_naturality_apply (animatedAlgebras.ofAlgebraFunctor k) 0 (nerveEquiv.symm R)).symm).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
        ((congrArg _ (ComposableArrows.ext₀ rfl)).trans (nerve.σ₀_mk₀_eq R)))
  have hv : IsOverArrow (SupportConditions.discretePoints k) (s ≫ q)
      (𝟙 (ULiftHom.objUp R)) (Edge.id v) := by
    rw [isOverArrow_id_iff_discreteEdge, Edge.id_edge, σ_naturality_apply (s ≫ q)]
    exact (congrArg _ hz).trans hdeg
  have hL' : IsOverArrow (SupportConditions.discretePoints k) (s ≫ q)
      (𝟙 (ULiftHom.objUp R)) L := by
    rw [isOverArrow_id_iff_discreteEdge]
    exact (congrArg (q.app _) hL).trans (hl.trans ((congrArg _ hz).trans hdeg))
  obtain ⟨t, ht⟩ := isOverComposite_of_vertical ((altSlice.leftFibrations_forget _).comp hq)
    (HomInitial.isStronglyInitial_identity x) L (Edge.id v) (Edge.id v) hL' hv hv
  refine ⟨(t.map s).ofEq hL (congrArg Edge.edge (Edge.map_id v s))
    (congrArg Edge.edge (Edge.map_id v s)), ?_⟩
  refine (show q.app _ (s.app _ t.simplex) = _ from ht).trans ?_
  rw [hz]
  refine Eq.trans ?_ (congrArg _ hdeg).symm
  rw [← discretePoints_app_mk₁]
  exact (σ_app_nerve (σ₀_mk₁ (𝟙 (ULiftHom.objUp R)))).symm

/-- A loop over a degeneracy at a point over a constant algebra fixing the class of a map is
homotopic to the constant one over degeneracies. -/
theorem exists_triangle_of_comp_eq {x z : X _⦋0⦌} {K : CommAlgCat.{u} k}
    (hz : q.app _ z = constantVertex K) (f : Edge x z) (l : Edge z z)
    (hl : q.app _ l.edge = (animatedAlgebras k).σ 0 (q.app _ z))
    (h : edgeClass f ≫ edgeClass l = edgeClass f) :
    ∃ t : Edge.CompStruct l (Edge.id z) (Edge.id z),
      q.app _ t.simplex = (animatedAlgebras k).σ 0 ((animatedAlgebras k).σ 0 (q.app _ z)) := by
  have := animatedAlgebras.quasicategory k
  let B : SSet.{u + 1} := animatedAlgebras k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex _ hz
  obtain ⟨z', c, hz', hc⟩ := hq.exists_edge_lift z j
  have hiso : IsIso (edgeClass c) := (SSet.isInvertibleEdge_iff_isIso_homMk c).1
    (hq.isInvertibleEdge_of_map (by
      rw [hc]
      exact (InfinityCat.isInvertibleEdge_iff_edge j).1 hj))
  obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq (inv (edgeClass c))
  obtain ⟨T⟩ := (TwoCells.nonempty_compStruct_iff c c' (Edge.id z)).2
    ((congrArg (_ ≫ ·) hc').trans ((IsIso.hom_inv_id _).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _).symm))
  have hsrc : B.δ 1 j.edge = q.app _ z := j.src_eq
  have htgt : B.δ 0 j.edge = q.app _ z' := j.tgt_eq.trans hz'.symm
  -- the composite with `c`, over `σ₀ j`
  obtain ⟨d, hd, ⟨A, hA⟩⟩ : ∃ d : Edge z z', q.app _ d.edge = j.edge ∧
      ∃ A : Edge.CompStruct l c d, q.app _ A.simplex = B.σ 0 j.edge := by
    obtain ⟨τ, hτ, hτf⟩ := hq.exists_lift_faces (n := 1) 1 (by decide)
      (fun i _ => if i = 0 then c.edge else l.edge) (B.σ 0 j.edge)
      (isCompatible_symm _ fun i i' hi hi' hii' => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 2 := by revert hi hi' hii'; decide +revert
        simp [c.src_eq, l.tgt_eq])
      (fun i hi => by
        obtain rfl | rfl : i = 0 ∨ i = 2 := by revert hi; decide +revert
        · simpa using hc.trans (δ_comp_σ_self_apply (i := (0 : Fin 2)) j.edge).symm
        · simpa using hl.trans ((congrArg (B.σ 0) hsrc.symm).trans
            (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) j.edge).symm))
    have t₀ : X.δ 0 τ = c.edge := by simpa using hτf 0 (by decide)
    have t₂ : X.δ 2 τ = l.edge := by simpa using hτf 2 (by decide)
    refine ⟨Edge.mk (X.δ 1 τ) ?_ ?_, ?_, Edge.CompStruct.mk τ t₂ t₀ rfl, hτ⟩
    · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
        ((congrArg (X.δ 1) t₂).trans l.src_eq)
    · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
        ((congrArg (X.δ 0) t₀).trans c.tgt_eq)
    · exact (δ_naturality_apply q 1 τ).trans
        ((congrArg (B.δ 1) hτ).trans (δ_comp_σ_succ_apply (i := (0 : Fin 2)) j.edge))
  -- the loop at the end, over `σ₁ j`
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle c.edge d.edge (B.σ 1 j.edge)
    (c.src_eq.trans d.src_eq.symm)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) j.edge).trans hc.symm)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) j.edge).trans hd.symm)
  let l' : Edge z' z' := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans c.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans d.tgt_eq))
  have hl' : q.app _ l'.edge = B.σ 0 (q.app _ z') :=
    (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl j.edge).trans
        (congrArg (B.σ 0) htgt)))
  obtain ⟨f', hf'⟩ := TwoCells.exists_homMk_eq (edgeClass f ≫ edgeClass c)
  have hfl : edgeClass f' ≫ edgeClass l' = edgeClass f' := by
    refine (congrArg (· ≫ edgeClass l') hf').trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (edgeClass f ≫ ·) ((TwoCells.nonempty_compStruct_iff c l' d).1
      ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩)).trans ?_
    refine (congrArg (edgeClass f ≫ ·)
      ((TwoCells.nonempty_compStruct_iff l c d).1 ⟨A⟩).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass c) h).trans hf'.symm)
  obtain ⟨D, hD⟩ := exists_triangle_of_comp_eq_discrete hq hz' f' l' hl' hfl
  -- back along `c`
  have hcdeg : q.app _ (X.σ 1 c.edge) = B.σ 1 j.edge :=
    (σ_naturality_apply q 1 c.edge).trans (congrArg (B.σ 1) hc)
  have hc₀ : X.δ 0 (X.σ 1 c.edge) = X.σ 0 z' :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl c.edge).trans
      (congrArg (X.σ 0) c.tgt_eq)
  obtain ⟨R, hR, hR₀, hR₁, hR₂⟩ := exists_face_one hq D.simplex (X.σ 1 c.edge) τ
    (B.σ 1 (B.σ 1 j.edge))
    (D.d₁.trans ((Edge.id_edge z').trans hc₀.symm)) D.d₂
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) c.edge).trans hτ₂.symm)
    (hD.trans ((congrArg (B.σ 0) ((congrArg (B.σ 0) htgt.symm).trans
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl j.edge).symm)).trans
      (δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (0 : Fin 2)) le_rfl _).symm))
    (hcdeg.trans (δ_comp_σ_succ_apply (i := (1 : Fin 3)) _).symm)
    (hτ.trans (((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (1 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 1) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) j.edge))).symm))
  have hR₀' : X.δ 0 R = X.σ 0 z' := hR₀.trans (D.d₀.trans (Edge.id_edge z'))
  have hR₁' : X.δ 1 R = c.edge :=
    hR₁.trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) c.edge)
  have hR₂' : X.δ 2 R = d.edge := hR₂.trans hτ₁
  have hR' : q.app _ R = B.σ 1 j.edge := hR.trans (δ_comp_σ_self_apply (i := (1 : Fin 3)) _)
  obtain ⟨P, hP, hP₀, hP₁, hP₂⟩ := exists_face_two hq (X.σ 1 c.edge) R A.simplex
    (B.σ 0 (B.σ 1 j.edge))
    (hc₀.trans hR₀'.symm)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) c.edge).trans A.d₀.symm)
    (hR₂'.trans A.d₁.symm)
    (hcdeg.trans (δ_comp_σ_self_apply (i := (0 : Fin 3)) _).symm)
    (hR'.trans (δ_comp_σ_succ_apply (i := (0 : Fin 3)) _).symm)
    (hA.trans ((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 0) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) j.edge))).symm)
  have hP₀' : X.δ 0 P = c.edge :=
    hP₀.trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) c.edge)
  have hP₁' : X.δ 1 P = c.edge := hP₁.trans hR₁'
  have hP₂' : X.δ 2 P = l.edge := hP₂.trans A.d₂
  have hP' : q.app _ P = B.σ 0 j.edge :=
    hP.trans ((δ_comp_σ_of_gt_apply (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 0) (δ_comp_σ_self_apply (i := (1 : Fin 2)) j.edge)))
  have hT₂ : B.δ 2 (q.app _ T.simplex) = j.edge :=
    (δ_naturality_apply q 2 T.simplex).symm.trans ((congrArg (q.app _) T.d₂).trans hc)
  have hT₁ : B.δ 1 (q.app _ T.simplex) = B.σ 0 (q.app _ z) :=
    (δ_naturality_apply q 1 T.simplex).symm.trans ((congrArg (q.app _) T.d₁).trans
      ((congrArg (q.app _) (Edge.id_edge z)).trans (σ_naturality_apply q 0 z)))
  obtain ⟨Q, hQ, hQ₀, hQ₁, hQ₂⟩ := exists_face_two hq T.simplex T.simplex P
    (B.σ 0 (q.app _ T.simplex)) rfl (T.d₂.trans hP₀'.symm) (T.d₂.trans hP₁'.symm)
    (δ_comp_σ_self_apply (i := (0 : Fin 3)) _).symm
    (δ_comp_σ_succ_apply (i := (0 : Fin 3)) _).symm
    (hP'.trans ((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 0) hT₂)).symm)
  exact ⟨Edge.CompStruct.mk Q (hQ₂.trans hP₂') (hQ₀.trans T.d₁) (hQ₁.trans T.d₁),
    hQ.trans ((δ_comp_σ_of_gt_apply (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 0) hT₁))⟩

/-- **Vertical homotopy.** Maps to a point over a constant algebra over one edge with one class
are homotopic over its degeneracy. -/
theorem exists_triangle_of_edgeClass_eq {x z : X _⦋0⦌} {K : CommAlgCat.{u} k}
    (hz : q.app _ z = constantVertex K) (e f : Edge x z) (hef : q.app _ e.edge = q.app _ f.edge)
    (h : edgeClass e = edgeClass f) :
    ∃ t : Edge.CompStruct f (Edge.id z) e,
      q.app _ t.simplex = (animatedAlgebras k).σ 1 (q.app _ e.edge) := by
  have := animatedAlgebras.quasicategory k
  let B : SSet.{u + 1} := animatedAlgebras k
  have he₀ : B.δ 0 (q.app _ e.edge) = q.app _ z :=
    (δ_naturality_apply q 0 e.edge).symm.trans (congrArg (q.app _) e.tgt_eq)
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hq.exists_triangle e.edge f.edge (B.σ 1 (q.app _ e.edge))
    (e.src_eq.trans f.src_eq.symm) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans hef)
  let l : Edge z z := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans f.tgt_eq))
  have hl : q.app _ l.edge = B.σ 0 (q.app _ z) :=
    (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
        (congrArg (B.σ 0) he₀)))
  have hel : edgeClass e ≫ edgeClass l = edgeClass e :=
    ((TwoCells.nonempty_compStruct_iff e l f).1 ⟨Edge.CompStruct.mk τ hτ₂ rfl hτ₁⟩).trans h.symm
  obtain ⟨D, hD⟩ := exists_triangle_of_comp_eq hq hz e l hl hel
  have he' : X.δ 0 (X.σ 1 e.edge) = X.σ 0 z :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e.edge).trans
      (congrArg (X.σ 0) e.tgt_eq)
  obtain ⟨R, hR, hR₀, hR₁, hR₂⟩ := exists_face_one hq D.simplex (X.σ 1 e.edge) τ
    (B.σ 1 (B.σ 1 (q.app _ e.edge)))
    (D.d₁.trans ((Edge.id_edge z).trans he'.symm)) D.d₂
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) e.edge).trans hτ₂.symm)
    (hD.trans ((congrArg (B.σ 0) ((congrArg (B.σ 0) he₀.symm).trans
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).symm)).trans
      (δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (0 : Fin 2)) le_rfl _).symm))
    ((σ_naturality_apply q 1 e.edge).trans (δ_comp_σ_succ_apply (i := (1 : Fin 3)) _).symm)
    (hτ.trans (((δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (1 : Fin 2)) (by decide) _).trans
      (congrArg (B.σ 1) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) (q.app _ e.edge)))).symm))
  exact ⟨Edge.CompStruct.mk R (hR₂.trans hτ₁) (hR₀.trans D.d₀)
      (hR₁.trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) e.edge)),
    hR.trans (δ_comp_σ_self_apply (i := (1 : Fin 3)) _)⟩

end LanglandsSpectral

end
