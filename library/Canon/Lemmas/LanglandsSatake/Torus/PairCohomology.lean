import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.LanglandsSatake.Torus.ConvolutionExchange

/-!
# The cohomology of a convolution on the Satake category of a torus

The cohomology of a convolution `A ⋆ B` is the tensor product of the cohomologies of `A` and `B`, by
a bijection under which the plain symmetry of the convolution is the exchange of the factors.

## Main results

* `LanglandsStatement.exchangeFactors_apply`: the components of an exchanged vector.
* `LanglandsStatement.pairToConvolution_bijective`: the cohomology of a convolution.
* `LanglandsStatement.exists_ι_eq_pairToConvolution_iff`: its part at one point.
* `LanglandsStatement.pairToConvolution_comp_exchangeFactors`: the symmetry on cohomology.
-/

noncomputable section

-- the commutative monoid of points of `Gr_T` needs nested instance searches
set_option maxSynthPendingDepth 4

universe u

open CategoryTheory MonoidalCategory Limits DirectSum LanglandsSatake.Torus

namespace LanglandsStatement

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {A B : TorusSatakeCat k M}

/-- The exchange of the factors, on a summand. -/
theorem exchangeFactors_lof (p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M)
    (v : ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k)) :
    exchangeFactors A B (lof k _ _ p v) = lof k _ _ p.swap
      ((β_ ((stalks k M).obj A p.1) ((stalks k M).obj B p.2)).hom.hom v) :=
  toModule_lof _ _ _

/-- The components of an exchanged vector. -/
theorem exchangeFactors_apply (v : pairCohomology A B)
    (p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M) :
    exchangeFactors A B v p =
      (β_ ((stalks k M).obj A p.2) ((stalks k M).obj B p.1)).hom.hom (v p.swap) := by
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add v w hv hw => rw [map_add]; exact (congrArg₂ _ hv hw).trans (map_add _ _ _).symm
  | of q w =>
    rw [← lof_eq_of k, exchangeFactors_lof, lof_eq_of, lof_eq_of]
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    by_cases h : (q₁, q₂) = (p₂, p₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [Prod.swap_prod_mk, of_eq_same]
    · have h' : (p₁, p₂).swap ≠ (q₁, q₂) := Ne.symm h
      rw [of_eq_of_ne _ _ _ fun h' => h (congrArg Prod.swap h'.symm), of_eq_of_ne _ _ _ h',
        map_zero]

/-- Exchanging the factors twice changes nothing. -/
@[simp]
theorem exchangeFactors_exchangeFactors (v : pairCohomology A B) :
    exchangeFactors B A (exchangeFactors A B v) = v := by
  refine DFinsupp.ext fun p => (exchangeFactors_apply _ p).trans ?_
  rw [exchangeFactors_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (SymmetricCategory.symmetry ((stalks k M).obj A p.1) ((stalks k M).obj B p.2))) (v p)

variable (A B)

/-- The comparison with the convolution on a summand, with the point `a + b` named. -/
theorem pairToConvolution_lof (p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M)
    (v : ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k))
    (y : TorusGrassmannianPoints k M)
    (hy : TwistedPoints.convolutionMap (TwistedPoints.ofPair p.1 p.2) = y) :
    pairToConvolution A B (lof k _ _ p v) =
      (ιConvolution ((stalks k M).obj A) ((stalks k M).obj B) (TwistedPoints.ofPair p.1 p.2)
        (TwistedPoints.basePoint_ofPair _ _) (TwistedPoints.fibrePoint_ofPair _ _) y hy ≫
        (stalksConvolveIso A B).inv y ≫
          Sigma.ι ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
            y).hom v := by
  obtain rfl : p.1 + p.2 = y := (TwistedPoints.convolutionMap_ofPair _ _).symm.trans hy
  exact toModule_lof _ _ _

/-- **The exchange of the factors is the plain symmetry of the convolution.** -/
theorem pairToConvolution_comp_exchangeFactors :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    pairToConvolution B A ∘ₗ exchangeFactors A B =
      (TorusSatakeCat.deRhamCohomology.map (β_ A B).hom).hom ∘ₗ pairToConvolution A B := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => ?_
  have h' : TwistedPoints.convolutionMap (TwistedPoints.ofPair p.2 p.1) = p.1 + p.2 :=
    (TwistedPoints.convolutionMap_ofPair _ _).trans (add_comm _ _)
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_stalks_plainBraiding A B
    (TwistedPoints.basePoint_ofPair p.1 p.2) (TwistedPoints.fibrePoint_ofPair p.1 p.2)
    (TwistedPoints.basePoint_ofPair p.2 p.1) (TwistedPoints.fibrePoint_ofPair p.2 p.1)
    (p.1 + p.2) (TwistedPoints.convolutionMap_ofPair _ _) h')) v
  have hinv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrFun (stalksConvolveIso B A).hom_inv_id (p.1 + p.2)))
  have hι := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Sigma.ι_map (fun y => (stalks k M).map (β_ A B).hom y) (p.1 + p.2)))
  refine (congrArg (pairToConvolution B A) (exchangeFactors_lof p v)).trans ?_
  refine (pairToConvolution_lof B A p.swap _ (p.1 + p.2) h').trans ?_
  refine Eq.trans ?_ (congrArg (TorusSatakeCat.deRhamCohomology.map (β_ A B).hom).hom
    (pairToConvolution_lof A B p v (p.1 + p.2) (TwistedPoints.convolutionMap_ofPair _ _))).symm
  refine Eq.trans ?_ (hι _).symm
  refine congrArg (Sigma.ι ((stalks k M).obj (convolve B A) :
    TorusGrassmannianPoints k M → ModuleCat.{u} k) (p.1 + p.2)).hom ?_
  exact (congrArg ((stalksConvolveIso B A).inv (p.1 + p.2)).hom h.symm).trans (hinv _)

/-- The exchange of the factors comes from an isomorphism of the convolutions. -/
theorem exists_map_comp_pairToConvolution : ∃ c : convolve A B ≅ convolve B A,
    (TorusSatakeCat.deRhamCohomology.map c.hom).hom ∘ₗ pairToConvolution A B =
      pairToConvolution B A ∘ₗ exchangeFactors A B :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  ⟨β_ A B, (pairToConvolution_comp_exchangeFactors A B).symm⟩

/-- The comparison on the summand of a point of the twisted product. -/
theorem pairToConvolution_ιMapObj (q : TwistedPoints k M)
    (v : twistedExterior ((stalks k M).obj A) ((stalks k M).obj B) q)
    (y : TorusGrassmannianPoints k M) (hy : TwistedPoints.convolutionMap q = y) :
    pairToConvolution A B (lof k _ _ (q.basePoint, q.fibrePoint) v) =
      (Sigma.ι ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
        y).hom (((stalksConvolveIso A B).inv y).hom
        (((twistedExterior ((stalks k M).obj A) ((stalks k M).obj B)).ιMapObj
          TwistedPoints.convolutionMap q y hy).hom v)) := by
  have hq : TwistedPoints.ofPair q.basePoint q.fibrePoint = q :=
    TwistedPoints.ext (TwistedPoints.basePoint_ofPair _ _) (TwistedPoints.fibrePoint_ofPair _ _)
  refine (pairToConvolution_lof A B (q.basePoint, q.fibrePoint) v y (by rw [hq, hy])).trans ?_
  rw [ιConvolution_congr _ _ hq, ιConvolution_rfl]
  rfl

/-- Every class of the cohomology of a convolution comes from the tensor product. -/
theorem pairToConvolution_surjective : Function.Surjective (pairToConvolution A B) := by
  rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
  refine congrArg ModuleCat.Hom.hom (?_ :
    ModuleCat.ofHom (LinearMap.range (pairToConvolution A B)).mkQ = 0)
  refine Sigma.hom_ext _ _ fun y => ?_
  rw [← cancel_epi ((stalksConvolveIso A B).inv y)]
  refine GradedObject.mapObj_ext _ _ _ _ fun q hq => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, pairToConvolution_ιMapObj A B q v y hq⟩

/-- The inclusion of the summand of a point of the twisted product. -/
def ιPairCohomology (q : TwistedPoints k M) :
    twistedExterior ((stalks k M).obj A) ((stalks k M).obj B) q ⟶
      ModuleCat.of k (pairCohomology A B) :=
  ModuleCat.ofHom (lof k _ (fun p : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M =>
    ((stalks k M).obj A p.1 ⊗ (stalks k M).obj B p.2 : ModuleCat.{u} k))
      (q.basePoint, q.fibrePoint))

/-- **The cohomology of a convolution is the tensor product of the cohomologies.** -/
theorem pairToConvolution_bijective : Function.Bijective (pairToConvolution A B) := by
  let d (y : TorusGrassmannianPoints k M) :=
    (twistedExterior ((stalks k M).obj A) ((stalks k M).obj B)).descMapObj
      TwistedPoints.convolutionMap (j := y) fun q _ => ιPairCohomology A B q
  let n : TorusSatakeCat.deRhamCohomology.obj (convolve A B) ⟶
      ModuleCat.of k (pairCohomology A B) :=
    Sigma.desc fun y => (stalksConvolveIso A B).hom y ≫ d y
  have h : n.hom ∘ₗ pairToConvolution A B = LinearMap.id :=
    DirectSum.linearMap_ext k fun p => LinearMap.ext fun v => by
      obtain ⟨q, rfl⟩ : ∃ q : TwistedPoints k M, (q.basePoint, q.fibrePoint) = p :=
        ⟨TwistedPoints.ofPair p.1 p.2, Prod.ext (TwistedPoints.basePoint_ofPair _ _)
          (TwistedPoints.fibrePoint_ofPair _ _)⟩
      refine (congrArg n.hom (pairToConvolution_ιMapObj A B q v _ rfl)).trans ?_
      have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Sigma.ι_desc (fun y =>
        (stalksConvolveIso A B).hom y ≫ d y) (TwistedPoints.convolutionMap q)))
      have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrFun (stalksConvolveIso A B).inv_hom_id (TwistedPoints.convolutionMap q)))
      have h₃ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (GradedObject.ι_descMapObj
        (twistedExterior ((stalks k M).obj A) ((stalks k M).obj B)) TwistedPoints.convolutionMap
        (fun q _ => ιPairCohomology A B q) q rfl)) v
      exact (h₁ _).trans ((congrArg (d _).hom (h₂ _)).trans h₃)
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h), pairToConvolution_surjective A B⟩

variable {A B}

/-- A vector with components only at the pairs of sum `g` goes to the stalk at `g`. -/
theorem exists_ι_eq_pairToConvolution {v : pairCohomology A B} {g : TorusGrassmannianPoints k M}
    (h : ∀ p, p.1 + p.2 ≠ g → v p = 0) :
    ∃ w, (Sigma.ι ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
      g).hom w = pairToConvolution A B v := by
  refine LinearMap.mem_range.1 ?_
  rw [← DFinsupp.sum_single (f := v), DFinsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hpg : p.1 + p.2 = g := by_contra fun hne => DFinsupp.mem_support_iff.1 hp (h p hne)
  refine ⟨_, (pairToConvolution_lof A B p (v p) g
    ((TwistedPoints.convolutionMap_ofPair _ _).trans hpg)).symm⟩

/-- A vector without components at the pairs of sum `g` has no component in the stalk at `g`. -/
theorem π_pairToConvolution_eq_zero {v : pairCohomology A B} {g : TorusGrassmannianPoints k M}
    (h : ∀ p, p.1 + p.2 = g → v p = 0) :
    (Sigma.π ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
      g).hom (pairToConvolution A B v) = 0 := by
  refine LinearMap.mem_ker.1 ?_
  rw [← DFinsupp.sum_single (f := v), DFinsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => LinearMap.mem_ker.2 ?_
  have hpg : p.1 + p.2 ≠ g := fun hpg => DFinsupp.mem_support_iff.1 hp (h p hpg)
  refine (congrArg _ (pairToConvolution_lof A B p (v p) _
    (TwistedPoints.convolutionMap_ofPair _ _))).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Sigma.ι_π_of_ne
    ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k) hpg)) _

/-- **The stalk of the convolution at `g`** is the sum of the `A_a ⊗ B_b` with `a + b = g`. -/
theorem exists_ι_eq_pairToConvolution_iff {v : pairCohomology A B}
    {g : TorusGrassmannianPoints k M} :
    (∃ w, (Sigma.ι ((stalks k M).obj (convolve A B) :
      TorusGrassmannianPoints k M → ModuleCat.{u} k) g).hom w = pairToConvolution A B v) ↔
      ∀ p, p.1 + p.2 ≠ g → v p = 0 := by
  refine ⟨fun ⟨w, hw⟩ p hp => ?_, exists_ι_eq_pairToConvolution⟩
  let F := ((stalks k M).obj (convolve A B) : TorusGrassmannianPoints k M → ModuleCat.{u} k)
  let v₁ : pairCohomology A B := v.filter fun p => p.1 + p.2 = g
  let v₂ : pairCohomology A B := v.filter fun p => ¬ p.1 + p.2 = g
  have hv : v₁ + v₂ = v := DFinsupp.filter_add_filter_not v _
  obtain ⟨w₁, hw₁⟩ := exists_ι_eq_pairToConvolution (v := v₁) (g := g) fun p hp =>
    DFinsupp.filter_apply_neg v hp
  have h₂ : pairToConvolution A B v₂ = (Sigma.ι F g).hom (w - w₁) :=
    (eq_sub_of_add_eq' ((congrArg (· + _) hw₁).trans ((map_add _ v₁ v₂).symm.trans
      ((congrArg _ hv).trans hw.symm)))).trans (map_sub (Sigma.ι F g).hom w w₁).symm
  have hπ : (Sigma.π F g).hom (pairToConvolution A B v₂) = 0 :=
    π_pairToConvolution_eq_zero fun p hp => DFinsupp.filter_apply_neg v (not_not.2 hp)
  have hid : (Sigma.π F g).hom ((Sigma.ι F g).hom (w - w₁)) = w - w₁ :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Sigma.ι_π_eq_id F g)) _
  rw [h₂, hid] at hπ
  rw [hπ, map_zero] at h₂
  have h0 : v₂ = 0 := (pairToConvolution_bijective A B).1 (h₂.trans (map_zero _).symm)
  exact (DFinsupp.filter_apply_pos v hp).symm.trans
    (congrArg (fun u : pairCohomology A B => u p) h0)

/-- Maps in the Satake category are determined by their effect on cohomology. -/
theorem deRhamCohomology_map_injective {C : TorusSatakeCat k M} {f g : A ⟶ C}
    (h : TorusSatakeCat.deRhamCohomology.map f = TorusSatakeCat.deRhamCohomology.map g) :
    f = g := by
  refine (stalksFullyFaithful (k := k) (M := M)).map_injective (funext fun y => ?_)
  refine (cancel_mono (Sigma.ι ((stalks k M).obj C : TorusGrassmannianPoints k M → ModuleCat.{u} k)
    y)).1 ?_
  refine (Sigma.ι_map (fun y => (stalks k M).map f y) y).symm.trans
    (Eq.trans ?_ (Sigma.ι_map (fun y => (stalks k M).map g y) y))
  exact congrArg
    (Sigma.ι ((stalks k M).obj A : TorusGrassmannianPoints k M → ModuleCat.{u} k) y ≫ ·) h

end LanglandsStatement

end
