/-
The singular cochains of the levels of an augmented semi-simplicial space are exact.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.NearFilling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Subcomplex
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Cochains

/-!
# Descent for singular cochains

The singular cochains of the levels of an augmented semi-simplicial space form a double complex.  If
the faces are proper, the levels have small cones and matching points are the faces of a point below
`N`, then the total complex is exact in the degrees below `N`.

## Main definition

* `FurtherNotions.WeightFiltration.augmentedCochains`: the double complex.

## Main result

* `FurtherNotions.WeightFiltration.exists_totalD_augmentedCochains_eq`: the exactness.
-/

open AlgebraicTopology CategoryTheory Filter TopologicalSpace Topology
open Set (diagonal)

namespace FurtherNotions.WeightFiltration

noncomputable section

universe u v w

section

variable {Y : ℕ → Type u} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- The **singular cochains of the levels** of an augmented semi-simplicial space. -/
@[reducible] def augmentedCochains (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    (k : Type w) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A] : DoubleComplex k where
  X p q := singularCochain (Y p) A q
  d p q := singularCoboundary k (Y p) A q
  δ p q := ∑ i : Fin (p + 1), (-1 : k) ^ (i : ℕ) • singularCochainMap k A q (d p i)
  d_d p q x := singularCoboundary_sq_apply k (Y p) A q x
  δ_δ p q x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine sum_sum_eq_zero (fun j i => ((-1 : k) ^ (i : ℕ) * (-1) ^ (j : ℕ)) •
      singularCochainMap k A q (d (p + 1) j) (singularCochainMap k A q (d p i) x))
      fun i j h => ?_
    have h' : (d p i).comp (d (p + 1) j.succ) = (d p j).comp (d (p + 1) i.castSucc) :=
      ContinuousMap.ext (hd p i j h)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, h', ← add_smul]
    simp [pow_succ, mul_comm]
  δ_d p q x := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      singularCochainMap_singularCoboundary]

end

section Small

variable {T : Type} [TopologicalSpace T] {k : Type w} [CommRing k] {A : Type v} [AddCommGroup A]
  [Module k A] {q : ℕ}

variable (k T A q) in
/-- The cochains that vanish on small simplices. -/
def smallVanishing : Submodule k (singularCochain T A q) where
  carrier := {x | ∀ᶠ σ in smallSimplices T q, x σ = 0}
  add_mem' hx hy := by
    filter_upwards [hx, hy] with σ h h'
    rw [Pi.add_apply, h, h', add_zero]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' c x hx := by
    filter_upwards [hx] with σ h
    rw [Pi.smul_apply, h, smul_zero]

/-- A cochain that vanishes on small simplices vanishes on the simplices near any point. -/
theorem exists_isVanishingOnSmall [MetrizableSpace T] {x : singularCochain T A q}
    (hx : x ∈ smallVanishing T k A q) :
    ∃ V ∈ 𝓝ˢ (diagonal T), IsVanishingOnSmall (Set.range fun b => {y | (y, b) ∈ V}) x := by
  obtain ⟨V, hV, h⟩ := eventually_smallSimplices.1 hx
  obtain ⟨W, hW, hWV⟩ := exists_trans_nhdsSet_diagonal hV
  refine ⟨W ∩ Prod.swap ⁻¹' W, inter_mem hW (tendsto_swap_nhdsSet_diagonal hW), ?_⟩
  rintro σ ⟨_, ⟨b, rfl⟩, hσ⟩
  exact h σ fun s t => hWV _ b _ (hσ ⟨s, rfl⟩).1 (hσ ⟨t, rfl⟩).2

/-- A cochain that vanishes on the simplices near any point vanishes on small ones. -/
theorem mem_smallVanishing {x : singularCochain T A q} {V : Set (T × T)} (hV : V ∈ 𝓝ˢ (diagonal T))
    (hx : IsVanishingOnSmall (Set.range fun b => {y | (y, b) ∈ V}) x) :
    x ∈ smallVanishing T k A q :=
  eventually_smallSimplices.2 ⟨V, hV, fun σ hσ =>
    hx σ ⟨_, ⟨SingularSimplex.toMap σ (stdSimplex.vertex 0), rfl⟩, by
      rintro _ ⟨s, rfl⟩
      exact hσ _ _⟩⟩

/-- The sets of the points near any point cover. -/
theorem iUnion_interior_near {V : Set (T × T)} (hV : V ∈ 𝓝ˢ (diagonal T)) :
    ⋃ N ∈ Set.range fun b : T => {y | (y, b) ∈ V}, interior N = Set.univ :=
  Set.eq_univ_of_forall fun b => Set.mem_biUnion ⟨b, rfl⟩ <| mem_interior_iff_mem_nhds.2 <|
    (Continuous.prodMk_left b).continuousAt (mem_nhdsSet_diagonal_iff.1 hV b)

/-- The coboundary of a cochain that vanishes on small simplices. -/
theorem singularCoboundary_mem_smallVanishing {x : singularCochain T A q}
    (hx : x ∈ smallVanishing T k A q) :
    singularCoboundary k T A q x ∈ smallVanishing T k A (q + 1) := by
  filter_upwards [eventually_all.2 fun j => (tendsto_δ j).eventually hx] with σ hσ
  rw [singularCoboundary_apply_eq_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hσ j, smul_zero]

/-- The pull-back of a cochain that vanishes on small simplices. -/
theorem singularCochainMap_mem_smallVanishing {T' : Type} [TopologicalSpace T'] (f : C(T', T))
     {x : singularCochain T A q} (hx : x ∈ smallVanishing T k A q) :
    singularCochainMap k A q f x ∈ smallVanishing T' k A q :=
  (tendsto_singularSimplexMap f).eventually hx

end Small

section Proper

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}
  (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
    d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
  {k : Type w} [CommRing k] {A : Type} [AddCommGroup A] [Module k A]

/-- The germs of the cochains of a family, along the small simplices. -/
def cochainGerms (x : (augmentedCochains hd k A).Total) (s : ℕ × ℕ) :
    (FilteredType.germs A).obj (.op ((simplexObject hd).model s)) :=
  Germ.ofFun (l := smallSimplices (Y s.1) s.2) (x s.1 s.2)

/-- The germs of a coboundary. -/
theorem cochainGerms_totalD (x : (augmentedCochains hd k A).Total) (s : ℕ × ℕ) :
    cochainGerms hd ((augmentedCochains hd k A).totalD x) s =
      Models.evaluate (FilteredType.germs A) (cochainGerms hd x) _
        ((simplexObject hd).boundary s) := by
  obtain ⟨p, q⟩ := s
  have hh : Models.evaluate (FilteredType.germs A) (cochainGerms hd x) _
      ((simplexObject hd).hboundary (p, q)) =
        cochainGerms hd ((augmentedCochains hd k A).horizontal x) (p, q) := by
    cases p with
    | zero => exact map_zero _
    | succ p =>
      rw [BiObject.hboundary, map_sum]
      refine (Finset.sum_congr rfl fun i _ => Models.evaluate_single _ _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (Germ.coeAddHom (smallSimplices (Y (p + 1)) q))
        (LinearMap.sum_apply _ _ _)).symm
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, ← TruncatedSpace.neg_one_pow_zsmul (k := k)]
      exact (map_zsmul (Germ.coeAddHom (M := A) (smallSimplices (Y (p + 1)) q)) _ _).symm
  have hv : Models.evaluate (FilteredType.germs A) (cochainGerms hd x) _
      ((simplexObject hd).vboundary (p, q)) =
        cochainGerms hd ((augmentedCochains hd k A).vertical x) (p, q) := by
    cases q with
    | zero => exact map_zero _
    | succ q =>
      rw [BiObject.vboundary, map_sum]
      refine (Finset.sum_congr rfl fun i _ => Models.evaluate_single _ _ _ _).trans ?_
      refine Eq.trans ?_ (congrArg (Germ.coeAddHom (smallSimplices (Y p) (q + 1)))
        (TruncatedSpace.neg_one_pow_zsmul (k := k) p (singularCoboundary k (Y p) A q (x p q))))
      have h : (-1 : ℤ) ^ p • singularCoboundary k (Y p) A q (x p q) =
          ∑ j : Fin (q + 2), ((-1 : ℤ) ^ p * (-1) ^ (j : ℕ)) •
            fun σ => x p q ((TopCat.toSSet.obj (TopCat.of (Y p))).δ j σ) := by
        funext σ
        rw [Pi.smul_apply, singularCoboundary_apply_eq_sum, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm
      rw [h, map_sum]
      exact Finset.sum_congr rfl fun j _ => (map_zsmul (Germ.coeAddHom (M := A) _) _ _).symm
  rw [BiObject.boundary, map_add, hh, hv, add_comm]
  rfl

/-- **Descent.**  The singular cochains of the levels of an augmented semi-simplicial space with
proper faces are exact in the degrees below which matching points are the faces of a point. -/
theorem exists_totalD_augmentedCochains_eq [∀ p, MetrizableSpace (Y p)]
    (hproper : ∀ p i, IsProperMap (d p i)) (K : ∀ p, SmallCones (Set.univ : Set (Y p))) {N : ℕ}
    (hfill : ∀ p < N, ∀ y, Filling.IsMatching (fun p i => d p i) p y → ∃ t, ∀ i, d p i t = y i)
    {n : ℕ} (hn : n < N) {x : (augmentedCochains hd k A).Total}
    (hx : x ∈ (augmentedCochains hd k A).cocycles n) :
    ∃ y, (augmentedCochains hd k A).totalD y = x := by
  -- exactness of the germs
  obtain ⟨ψ, hψ, hψ'⟩ := Models.exists_evaluate_eq (F := FilteredType.germs A)
    (simplexObject hd).isBoundary (n := n)
    (fun l hl s z hz hDz => (simplexCones hd K _).exists_operator_eq
      (exists_face_simplexCones_eq hd hproper K hfill _) (hl.trans_lt hn) hz hDz)
    (cochainGerms hd x) fun s _ => by
      rw [← cochainGerms_totalD, hx.2]
      rfl
  have hψ'' : ∃ y, cochainGerms (k := k) hd y = ψ := by
    choose y hy using fun s => Quot.exists_rep (ψ s)
    exact ⟨fun p q => y (p, q), funext hy⟩
  obtain ⟨y, rfl⟩ := hψ''
  have hxy : ∀ s, cochainGerms hd x s =
      cochainGerms hd ((augmentedCochains hd k A).totalD y) s := by
    intro s
    by_cases hs : BiObject.deg s = n
    · rw [hψ' s hs, cochainGerms_totalD]
    · have h0 : cochainGerms hd x s = 0 := by
        rw [cochainGerms, hx.1 s.1 s.2 hs]
        rfl
      rw [h0, cochainGerms_totalD]
      rcases h : BiObject.deg s with _ | l
      · rw [(simplexObject hd).isBoundary.zero s h, map_zero]
      · rw [Models.evaluate_congr (ψ := fun _ => 0) (fun t ht => hψ t (by omega))
          ((simplexObject hd).isBoundary.succ l s h), Models.evaluate_zero]
  -- exactness of the cochains that vanish on small simplices
  obtain ⟨w, hw⟩ := DoubleComplex.exists_totalD_eq_of_mem
    (K := augmentedCochains hd k A) (fun p q => smallVanishing (Y p) k A q)
    (fun p q x hx => singularCoboundary_mem_smallVanishing hx)
    (fun p q x hx => by
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (singularCochainMap_mem_smallVanishing (d p i) hx))
    (fun p x hx hdx => by
      obtain ⟨V, hV, h⟩ := exists_isVanishingOnSmall hx
      exact (exists_small_cochain_operators (iUnion_interior_near hV)).2.1 x h hdx)
    (fun p q x hx hdx => by
      obtain ⟨V, hV, h⟩ := exists_isVanishingOnSmall hx
      obtain ⟨y, hy, hyx⟩ :=
        (exists_small_cochain_operators (iUnion_interior_near hV)).2.2 q x h hdx
      exact ⟨y, mem_smallVanishing hV hy, hyx⟩)
    (x := x - (augmentedCochains hd k A).totalD y)
    (fun p q => (Germ.coe_eq.1 (hxy (p, q))).mono fun σ hσ => sub_eq_zero.2 hσ)
    (by rw [map_sub, hx.2, DoubleComplex.totalD_totalD, sub_zero])
  exact ⟨w + y, by rw [map_add, hw, sub_add_cancel]⟩

end Proper

end

end FurtherNotions.WeightFiltration
