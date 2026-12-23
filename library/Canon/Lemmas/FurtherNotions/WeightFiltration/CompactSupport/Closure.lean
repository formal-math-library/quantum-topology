/-
The closure of a difference of two projective varieties.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ClosedInterior
import Canon.Lemmas.Grassmannian.CoframeSection
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Scaling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.SmoothCover
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.ZariskiClosure

/-!
# The closure of a difference of two closed sets

The closure, for the usual topology, of the difference of two Zariski closed sets of pairs of
subspaces is Zariski closed.  The homogeneous coordinates of its members are in the closure of the
difference of two algebraic cones, and the latter is algebraic.

## Main results

* `FurtherNotions.WeightFiltration.isZariskiClosedPair_closure_sdiff`
* `FurtherNotions.WeightFiltration.IsClosedLocus.closure_diff`
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ} {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- A pair depends continuously on its homogeneous coordinates. -/
theorem continuous_of_mem_segreCone {X : Type*} [TopologicalSpace X]
    {x : X → (Fin a → Fin n) × (Fin b → Fin n) → ℂ} (hx : Continuous x)
    {W : X → Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    (h : ∀ y, x y ∈ segreCone (Pi.basisFun ℂ (Fin n)) {W y}) : Continuous W := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨I, J, hIJ⟩ := exists_ne_zero_of_mem_segreCone (h y)
  refine ContinuousAt.prodMk
    (continuousAt_of_pluckerCoord isOpen_univ (mem_univ y)
      (f := fun v y => ∑ K : Fin a → Fin n, (∏ j, v j (K j)) * x y (K, J)) (fun v => by fun_prop)
      ⟨fun j => Pi.single (I j) 1, ?_⟩ fun z _ φ hφ v w => ?_)
    (continuousAt_of_pluckerCoord isOpen_univ (mem_univ y)
      (f := fun v y => ∑ K : Fin b → Fin n, (∏ j, v j (K j)) * x y (I, K)) (fun v => by fun_prop)
      ⟨fun j => Pi.single (J j) 1, ?_⟩ fun z _ φ hφ v w => ?_)
  · rwa [sum_prod_single_mul I fun K => x y (K, J)]
  · obtain ⟨c, hc⟩ := (isPluckerMultiple_of_mem_segreCone (h z) I J).1.exists_eq_mul hφ
    rw [hc, hc]
    ring
  · rwa [sum_prod_single_mul J fun K => x y (I, K)]
  · obtain ⟨c, hc⟩ := (isPluckerMultiple_of_mem_segreCone (h z) I J).2.exists_eq_mul hφ
    rw [hc, hc]
    ring

/-- The pairs all of whose homogeneous coordinates belong to an algebraic set form a Zariski closed
set. -/
theorem isZariskiClosedPair_segreCone_subset {C : Set ((Fin a → Fin n) × (Fin b → Fin n) → ℂ)}
    (hC : IsZariskiClosed C) :
    IsZariskiClosedPair {W | segreCone (Pi.basisFun ℂ (Fin n)) {W} ⊆ C} := by
  obtain ⟨P, hP⟩ := hC
  let e := Pi.basisFun ℂ (Fin n)
  let F (c : ℂˣ) (K : (Fin a → Fin n) × (Fin b → Fin n)) :
      MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ :=
    MvPolynomial.C (c : ℂ) * (X (Sum.inl (e ∘ K.1)) * X (Sum.inr (e ∘ K.2)))
  have heval : ∀ φ ψ (c : ℂˣ) p, eval (pairCoord φ ψ) (bind₁ (F c) p) =
      eval (fun K => c * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2))) p :=
    fun φ ψ c p => (eval₂Hom_bind₁ (RingHom.id ℂ) _ _ p).trans (congrArg (eval · p)
      (funext fun K => by simp [F, pairCoord]))
  convert isZariskiClosedPair_iInter fun q : ℂˣ × P =>
    isZariskiClosedPair_forall_eval_eq_zero (bind₁ (F q.1) q.2.1) using 1
  ext W
  simp only [mem_iInter, mem_ofPred_eq, heval]
  refine ⟨fun h q φ ψ hφ hψ => (hP _).1 (h ⟨W, rfl, φ, ψ, hφ, hψ, q.1, fun K => rfl⟩) _ q.2.2, ?_⟩
  rintro h x ⟨_, rfl, φ, ψ, hφ, hψ, c, hc⟩
  exact (hP x).2 fun p hp => funext hc ▸ h (c, ⟨p, hp⟩) φ ψ hφ hψ

/-- A pair is in the closure of `S` if its homogeneous coordinates are in that of the cone. -/
theorem mem_closure_of_mem_closure_segreCone
    {W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b}
    {x : (Fin a → Fin n) × (Fin b → Fin n) → ℂ} (hx : x ∈ segreCone (Pi.basisFun ℂ (Fin n)) {W})
    (h : x ∈ closure (segreCone (Pi.basisFun ℂ (Fin n)) S)) : W ∈ closure S := by
  let X := {y // ∃ W : Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b,
    y ∈ segreCone (Pi.basisFun ℂ (Fin n)) {W}}
  let w (y : X) := y.2.choose
  have hw (y : X) : y.1 ∈ segreCone (Pi.basisFun ℂ (Fin n)) {w y} := y.2.choose_spec
  have hxS : (⟨x, W, hx⟩ : X) ∈ closure {y | y.1 ∈ segreCone (Pi.basisFun ℂ (Fin n)) S} := by
    refine closure_subtype.2 (closure_mono ?_ h)
    rintro y ⟨W, hW, hy⟩
    exact ⟨⟨y, W, W, rfl, hy⟩, ⟨W, hW, hy⟩, rfl⟩
  have hW : w ⟨x, W, hx⟩ = W := (mem_insert_segreCone_iff (hw ⟨x, W, hx⟩)).1 (Or.inr hx)
  exact hW ▸ map_mem_closure (continuous_of_mem_segreCone continuous_subtype_val hw) hxS
    fun y hy => (mem_insert_segreCone_iff (hw y)).1 (Or.inr hy)

/-- In a coordinate space the closure of a difference of two Zariski closed sets is Zariski
closed. -/
theorem isZariskiClosedPair_closure_sdiff_coordinates (hS : IsZariskiClosedPair S)
    (hT : IsZariskiClosedPair T) : IsZariskiClosedPair (closure (S \ T)) := by
  let e := Pi.basisFun ℂ (Fin n)
  let D := insert 0 (segreCone e S) \ insert 0 (segreCone e T)
  have hD : ∀ {W x}, x ∈ segreCone e {W} → (x ∈ D ↔ W ∈ S \ T) := fun hx =>
    and_congr (mem_insert_segreCone_iff hx) (mem_insert_segreCone_iff hx).not
  have hQ : IsZariskiClosedPair {W | segreCone e {W} ⊆ closure D} :=
    isZariskiClosedPair_segreCone_subset ((isZariskiClosed_insert_segreCone e hS).closure_sdiff
      (isZariskiClosed_insert_segreCone e hT))
  have hsub : S \ T ⊆ {W | segreCone e {W} ⊆ closure D} := fun W hW x hx =>
    subset_closure ((hD hx).2 hW)
  convert hQ using 1
  refine (closure_minimal hsub (isClosed_of_isZariskiClosedPair hQ)).antisymm fun W hW => ?_
  obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
  obtain ⟨ψ, hψ⟩ := exists_isCoframe W.2
  obtain ⟨x, hx⟩ : ∃ x, x ∈ segreCone e {W} := ⟨_, W, rfl, φ, ψ, hφ, hψ, 1, fun K => rfl⟩
  refine mem_closure_of_mem_closure_segreCone hx (closure_mono (fun y hy => ?_) (hW hx))
  obtain rfl | ⟨W, -, h⟩ := hy.1
  · exact absurd (Or.inl rfl) hy.2
  · exact ⟨W, (hD ⟨W, rfl, h⟩).1 hy, h⟩

/-- The closure of a difference of two Zariski closed sets is Zariski closed. -/
theorem isZariskiClosedPair_closure_sdiff {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {S T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (hS : IsZariskiClosedPair S) (hT : IsZariskiClosedPair T) :
    IsZariskiClosedPair (closure (S \ T)) := by
  let B := finBasis ℂ V
  obtain ⟨e₁, h₁⟩ := exists_homeomorph_coordinates B a
  obtain ⟨e₂, h₂⟩ := exists_homeomorph_coordinates B b
  let e := e₁.prodCongr e₂
  have he : IsRegularPairMap univ univ fun W => ⟨e W.1, mem_univ _⟩ :=
    isRegularPairMap_of_comap _ B.equivFun.toLinearMap (fun W => h₁ W.1.1) fun W => h₂ W.1.2
  have hsymm : ∀ {c} (e : Grassmannian ℂ (Fin (finrank ℂ V) → ℂ) c ≃ₜ Grassmannian ℂ V c),
      (∀ W, (e W).toSubmodule = W.toSubmodule.comap B.equivFun.toLinearMap) →
        ∀ W, (e.symm W).toSubmodule = W.toSubmodule.comap B.equivFun.symm.toLinearMap := by
    intro c e he W
    conv_rhs => rw [← e.apply_symm_apply W, he]
    exact Submodule.ext fun x => (congrArg (· ∈ (e.symm W).toSubmodule)
      (B.equivFun.apply_symm_apply x)).to_iff.symm
  have he' : IsRegularPairMap univ univ fun W => ⟨e.symm W.1, mem_univ _⟩ :=
    isRegularPairMap_of_comap _ B.equivFun.symm.toLinearMap (fun W => hsymm e₁ h₁ W.1.1)
      fun W => hsymm e₂ h₂ W.1.2
  have h := isZariskiClosedPair_preimage he' isZariskiClosedPair_univ
    (isZariskiClosedPair_closure_sdiff_coordinates
      (isZariskiClosedPair_preimage he isZariskiClosedPair_univ hS)
      (isZariskiClosedPair_preimage he isZariskiClosedPair_univ hT))
  convert h using 1
  simp only [mem_univ, exists_true_left]
  rw [show {W | e W ∈ S} \ {W | e W ∈ T} = e ⁻¹' (S \ T) from rfl, ← e.preimage_closure]
  ext W
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → SmoothProjectiveVariety}

/-- Families of points are the points of a projective variety also as a space. -/
theorem isClosedEmbedding_familyPoint : IsClosedEmbedding (familyPoint Y) := by
  let E := coordinateEquiv fun i => (Y i).dim
  have h := isZariskiClosedPair_range_productPair E _ fun i => (Y i).isZariskiClosed
  have := h.compactSpace
  have := fun i => t2Space_pairs (Y i).points
  let e : range (productPair E fun i => (Y i).points) ≃ ∀ i, (Y i).points :=
    ⟨factor E _, fun x => ⟨familyPoint Y x, x, rfl⟩,
      fun y => Subtype.ext (productPair_factor E _ y), factor_productPair E _⟩
  have he : Continuous e := continuous_pi fun i =>
    continuous_of_isRegularPairMap (isRegularPairMap_factor E _ i)
  exact (isClosed_of_isZariskiClosedPair h).isClosedEmbedding_subtypeVal.comp
    he.homeoOfEquivCompactToT2.symm.isClosedEmbedding

/-- The closure of a difference of two closed sets of families of points is closed. -/
theorem IsClosedLocus.closure_diff {R R' : Set (∀ i, (Y i).points)} (hR : IsClosedLocus Y R)
    (hR' : IsClosedLocus Y R') : IsClosedLocus Y (closure (R \ R')) := by
  have h := isZariskiClosedPair_closure_sdiff hR hR'
  rwa [← image_sdiff isClosedEmbedding_familyPoint.injective,
    isClosedEmbedding_familyPoint.closure_image_eq] at h

end FurtherNotions.WeightFiltration
