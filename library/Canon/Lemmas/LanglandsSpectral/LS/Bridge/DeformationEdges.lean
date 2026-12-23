import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DeformationPaths
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.SquareTriangles
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.VerticalLoops

/-!
# Components of deformations as classes of paths

Over a field two deformations of a point are in one component exactly when a map over the
identity takes one class of paths to the other.

## Main results

* `LanglandsSpectral.π₀_mk_eq_iff_exists_edge`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ : Y.points _⦋0⦌} {M : SimplicialObject (ModuleCat.{u} K)}
  (hσ : Y.proj.app _ σ = pointVertex K)

include hσ

/-- **One component means one class after a map over the identity.** -/
theorem π₀_mk_eq_iff_exists_edge (z z' : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    π₀.mk z = π₀.mk z' ↔
      ∃ ε : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z)))
          (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z'))),
        Y.proj.app _ ε.edge = (animatedAlgebras k).σ 0
            ((animatedAlgebras k).δ 1 (SSet.yonedaEquiv (augmentationPath M))) ∧
          edgeClass ε ≫ edgeClass (deformationEdge z') = edgeClass (deformationEdge z) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let A : SSet.{u + 1} := animatedAlgebras k
  let a := SSet.yonedaEquiv (augmentationPath M)
  have hproj : ∀ (m : (Δ[1] : SSet.{u + 1}) ⟶ Y.points), m ≫ Y.proj = augmentationPath M →
      Y.proj.app _ (SSet.yonedaEquiv m) = a := fun m hm =>
    (SSet.yonedaEquiv_comp m Y.proj).symm.trans (congrArg SSet.yonedaEquiv hm)
  constructor
  · intro h
    obtain ⟨H, hH, h₀, h₁, hend⟩ := (π₀_mk_eq_iff_exists_square hσ z z').1 h
    obtain ⟨S₂, S₀, S₁⟩ := faces_startTriangle.{u + 1}
    obtain ⟨E₂, E₀, E₁⟩ := faces_endTriangle.{u + 1}
    have hface : ∀ (i : Fin 3) (m : (Δ[2] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]),
        Y.points.δ i (SSet.yonedaEquiv (m ≫ H)) = SSet.yonedaEquiv ((stdSimplex.δ i ≫ m) ≫ H) :=
      fun i m => by rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
    let ε : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z)))
        (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z'))) :=
      Edge.mk (SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H))
        (by
          rw [← h₀, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
            (square_hom_ext
              (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
              (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))))
        (by
          rw [← h₁, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc]
          exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
            (square_hom_ext
              (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
              (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))))
    obtain ⟨D, hD⟩ : ∃ D : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z))) σ,
        D.edge = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ H) := by
      refine ⟨Edge.mk _ ?_ ?_, rfl⟩
      · rw [← h₀, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
          (square_hom_ext
            (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
            (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))
      · refine Eq.trans ?_ (deformationEdge z').tgt_eq
        show _ = Y.points.δ 0 (SSet.yonedaEquiv (deformationPath z'))
        rw [← h₁, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
          ← Category.assoc, ← Category.assoc]
        exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
          (square_hom_ext
            (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
            (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))
    refine ⟨ε, ?_, ?_⟩
    · show Y.proj.app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hH, lift_fst_assoc,
        show SSet.const (stdSimplex.obj₀Equiv.symm 0) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from
            SSet.yonedaEquiv.injective (by ext i; fin_cases i <;> rfl),
        Category.assoc, stdSimplex.yonedaEquiv_σ_comp, stdSimplex.yonedaEquiv_δ_comp]
    · have hid : (Edge.id σ).edge = SSet.yonedaEquiv (SSet.const σ : (Δ[1] : SSet.{u + 1}) ⟶ _) :=
        (Edge.id_edge σ).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.points.map φ.op σ)
          (SimplexCategory.isTerminalZero.hom_ext _ _))
      have hT := (TwoCells.nonempty_compStruct_iff ε (deformationEdge z') D).1
        ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (startTriangle ≫ H))
          ((hface 2 _).trans (congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₂))
          ((hface 0 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₀).trans
            (congrArg SSet.yonedaEquiv h₁)))
          ((hface 1 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₁).trans hD.symm))⟩
      have hL := (TwoCells.nonempty_compStruct_iff (deformationEdge z) (Edge.id σ) D).1
        ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (endTriangle ≫ H))
          ((hface 2 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₂).trans
            (congrArg SSet.yonedaEquiv h₀)))
          ((hface 0 _).trans (((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₀).trans
            (congrArg SSet.yonedaEquiv hend)).trans hid.symm))
          ((hface 1 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₁).trans hD.symm))⟩
      exact hT.trans (hL.symm.trans ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
        (V := (truncation 2).obj Y.points) σ)).trans (Category.comp_id _)))
  · rintro ⟨ε, hε, hcl⟩
    let e' := deformationEdge z'
    let e := deformationEdge z
    have he : Y.proj.app _ e.edge = a := hproj _ (deformationPath_proj z)
    have he' : Y.proj.app _ e'.edge = a := hproj _ (deformationPath_proj z')
    obtain ⟨τ, hτ, hτf⟩ := Y.property.exists_lift_faces (n := 1) 1 (by decide)
      (fun j _ => if j = 0 then e'.edge else ε.edge) (A.σ 0 a)
      (isCompatible_symm _ fun j j' hj hj' hjj' => by
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 2 := by revert hj hj' hjj'; decide +revert
        simp [e'.src_eq, ε.tgt_eq])
      (fun j hj => by
        obtain rfl | rfl : j = 0 ∨ j = 2 := by revert hj; decide +revert
        · simpa using he'.trans (δ_comp_σ_self_apply (i := (0 : Fin 2)) a).symm
        · simpa using hε.trans
            (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) a).symm)
    have t₀ : Y.points.δ 0 τ = e'.edge := by simpa using hτf 0 (by decide)
    have t₂ : Y.points.δ 2 τ = ε.edge := by simpa using hτf 2 (by decide)
    let f : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z))) σ := Edge.mk (Y.points.δ 1 τ)
      ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
        ((congrArg (Y.points.δ 1) t₂).trans ε.src_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
        ((congrArg (Y.points.δ 0) t₀).trans e'.tgt_eq))
    have hf : Y.proj.app _ f.edge = a :=
      (δ_naturality_apply Y.proj 1 τ).trans
        ((congrArg (A.δ 1) hτ).trans (δ_comp_σ_succ_apply (i := (0 : Fin 2)) a))
    have hfcl : edgeClass e = edgeClass f :=
      hcl.symm.trans ((TwoCells.nonempty_compStruct_iff ε e' f).1
        ⟨Edge.CompStruct.mk τ t₂ t₀ rfl⟩)
    obtain ⟨t, ht⟩ := exists_triangle_of_edgeClass_eq Y.property hσ e f (he.trans hf.symm) hfcl
    -- the deformation of the composite
    obtain ⟨w, hw⟩ := exists_deformationPath_eq hσ (SSet.yonedaEquiv.symm f.edge)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hf))
      ((SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_const, show SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
            stdSimplex.δ (0 : Fin 2) from SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl),
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact f.tgt_eq)))
    obtain ⟨A₀, A₁, Aend, Abase⟩ := sides_endCollapse.{u + 1}
    obtain ⟨B₀, B₁, Bend, Bbase⟩ := sides_startCollapse.{u + 1}
    have hside : ∀ (i : Fin 3) (s : Y.points _⦋2⦌) (m : Y.points _⦋1⦌),
        Y.points.δ i s = m → stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s = SSet.yonedaEquiv.symm m :=
      fun i s m h => by rw [stdSimplex.δ_comp_yonedaEquiv_symm, h]
    refine ((π₀_mk_eq_iff_exists_square hσ w z).2
      ⟨startCollapse ≫ SSet.yonedaEquiv.symm t.simplex, ?_, ?_, ?_, ?_⟩).symm.trans
      ((π₀_mk_eq_iff_exists_square hσ w z').2
        ⟨endCollapse ≫ SSet.yonedaEquiv.symm τ, ?_, ?_, ?_, ?_⟩)
    · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ← Bbase, Category.assoc]
      refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp]
      exact ht.trans (congrArg _ he)
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) B₀)).trans ?_
      exact (hside 2 _ _ t.d₂).trans hw.symm
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) B₁)).trans ?_
      exact (hside 1 _ _ t.d₁).trans (Equiv.symm_apply_apply _ _)
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) Bend)).trans ?_
      refine (hside 0 _ _ t.d₀).trans (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, Edge.id_edge]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.points.map φ.op σ)
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    · rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ← Abase, Category.assoc]
      refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp]
      exact hτ
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) A₀)).trans ?_
      exact (hside 1 _ _ rfl).trans hw.symm
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) A₁)).trans ?_
      exact (hside 0 _ _ t₀).trans (Equiv.symm_apply_apply _ _)
    · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) Aend)).trans ?_
      rw [SSet.const_comp]
      refine congrArg SSet.const (Eq.trans ?_ e'.tgt_eq)
      rw [← t₀, ← SSet.yonedaEquiv_const ((SSet.yonedaEquiv.symm τ).app _ _),
        ← SSet.const_comp, show SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
            SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl),
        Category.assoc, stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]

end LanglandsSpectral

end
