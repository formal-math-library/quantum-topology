import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProduct

/-!
# The right unit law for the product of the sphere

With one point fixed, both sides of the right unit law are maps of spectra out of the sphere, so it
is enough to compare them on the points of the unit.

## Main results

* `FoundationalLemmas.SAlgebra.sphereMul_unit_right`: the right unit law.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {R : LSpectrum 𝕃}
  (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) R.A.obj)
  (huniv : ∀ (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj),
    ∃! φ : R.A ⟶ Y, ∀ V, (φ.hom.map V).comp (η.map V) = f.map V)
  (hη : ∀ (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1),
    LSpectrum.act R k V (η.map V (OnePoint.some v, OnePoint.some 0)) =
      η.map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩, OnePoint.some 0))

/-- The value of `g ∘ i₁`, written as `(g ∘ t) ∘ i₂` for the transposition `t`. -/
theorem restrictSecond_swap_apply (g : Iso2 U) (u : U) :
    (g.permRight (Equiv.swap 0 1)).restrictSecond u = g (toLp 2 ![u, 0]) := by
  refine congrArg g.toLinearIsometry ?_
  ext i
  fin_cases i <;> rfl

/-- `(g ∘ i₁) V` lies in `g(V ⊕ V₁)`. -/
theorem mapIsometry_swap_le (g : Iso2 U) (V V₁ : allLevels U) :
    (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V).1 ≤
      (mapIsometry g.toLinearIsometry (pair V V₁)).1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, mem_pair.2 ⟨hu, zero_mem _⟩, (restrictSecond_swap_apply g u).symm⟩

/-- `g(0, v)` lies in `g(V ⊕ V₁) - (g ∘ i₁) V`. -/
theorem mem_inf_orthogonal_swap (g : Iso2 U) (V V₁ : allLevels U) (v : V₁.1) :
    g (toLp 2 ![0, (v : U)]) ∈ (mapIsometry g.toLinearIsometry (pair V V₁)).1 ⊓
      (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V).1ᗮ := by
  refine ⟨⟨_, mem_pair.2 ⟨zero_mem _, v.2⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  change inner ℝ ((g.permRight (Equiv.swap 0 1)).restrictSecond u) _ = (0 : ℝ)
  rw [restrictSecond_swap_apply]
  refine (g.toLinearIsometry.inner_map_map _ _).trans ?_
  simp [PiLp.inner_apply, Fin.sum_univ_two]

include huniv hη in
/-- `μ_g(x, η v) = (g ∘ i₁) x + g(0, v)`, as maps in `x`. -/
theorem productHom_unit_right (g : Iso2 U) {V₁ : allLevels U} (v : V₁.1) (V : allLevels U)
    (h : (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V).1 ≤
      (mapIsometry g.toLinearIsometry (pair V V₁)).1)
    (b : ↥((mapIsometry g.toLinearIsometry (pair V V₁)).1 ⊓
      (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V).1ᗮ))
    (hb : (b : U) = g (toLp 2 ![0, (v : U)])) (x : R.A.obj.space V) :
    (productHom η huniv g (η.map V₁ (OnePoint.some v, OnePoint.some 0))).hom.map V x =
      R.A.obj.structureMap _ _ h (LSpectrum.act R (g.permRight (Equiv.swap 0 1)).restrictSecond V x,
        OnePoint.some b) := by
  let k := (g.permRight (Equiv.swap 0 1)).restrictSecond
  have hlev : ∀ V : allLevels U, (mapIsometry k.toLinearIsometry V).1 ≤
      (mapIsometry g.toLinearIsometry (pair V V₁)).1 := fun V => mapIsometry_swap_le g V V₁
  have hv : ∀ V : allLevels U, g (toLp 2 ![0, (v : U)]) ∈
      (mapIsometry g.toLinearIsometry (pair V V₁)).1 ⊓ (mapIsometry k.toLinearIsometry V).1ᗮ :=
    fun V => mem_inf_orthogonal_swap g V V₁ v
  obtain rfl : b = ⟨_, hv V⟩ := Subtype.ext hb
  refine (eq_productHom_of_family η huniv g _
    (fun V => (R.A.obj.structureMap _ _ (hlev V)).comp
      ((LSpectrum.act R k V).prodMk (.const _ (OnePoint.some ⟨_, hv V⟩))))
    (fun V => ?_) (fun V W hVW z a => ?_) (fun V w => ?_) V x).symm
  · exact (congrArg (fun z => R.A.obj.structureMap _ _ (hlev V) (z, OnePoint.some ⟨_, hv V⟩))
      (act_base R k V)).trans (R.A.obj.structureMap_base _ _ _ _)
  · have ha : k (a : U) ∈ (mapIsometry k.toLinearIsometry W).1 ⊓
        (mapIsometry k.toLinearIsometry V).1ᗮ := by
      refine ⟨Submodule.mem_map_of_mem a.2.1, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (k.toLinearIsometry.inner_map_map u _).trans (a.2.2 u hu)
    refine (congrArg (fun z => R.A.obj.structureMap _ _ (hlev W) (z, OnePoint.some ⟨_, hv W⟩))
      (act_structureMap_apply R k hVW z a ⟨_, ha⟩ rfl)).trans ?_
    refine structureMap_square R.A.obj _ _ _ _ _ _ _ _ _ ?_
    change k (a : U) + g (toLp 2 ![0, (v : U)]) =
      g (toLp 2 ![0, (v : U)]) + g (toLp 2 ![(a : U), 0])
    rw [restrictSecond_swap_apply, add_comm]
  · refine (congrArg (fun z => R.A.obj.structureMap _ _ (hlev V) (z, OnePoint.some ⟨_, hv V⟩))
      (hη k V w)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => R.A.obj.structureMap _ _ (map_restrictSecond_le g V V₁)
      (z, OnePoint.some ⟨_, left_vector_mem g w⟩)) (hη g.restrictSecond V₁ v)).symm
    refine (η.map_structureMap _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (η.map_structureMap _ _ _ _ _ _))
    refine congrArg (fun p => η.map (mapIsometry g.toLinearIsometry (pair V V₁))
      (OnePoint.some p, OnePoint.some 0)) (Subtype.ext ?_)
    change k (w : U) + g (toLp 2 ![0, (v : U)]) =
      g.restrictSecond (v : U) + g (toLp 2 ![(w : U), 0])
    rw [restrictSecond_swap_apply, restrictSecond_toLp, add_comm]

include hη in
/-- The right unit law `μ_g(x, η v) = (g ∘ i₁) x + g(0, v)`. -/
theorem sphereMul_unit_right (g : Iso2 U) (V₀ V₁ W : allLevels U)
    (hW : W.1 = (imageLevel g ![V₀, V₁]).1)
    (hle : (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V₀).1 ≤ W.1)
    (x : R.A.obj.space V₀) (v : V₁.1)
    (b : ↥(W.1 ⊓
      (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V₀).1ᗮ))
    (hb : (b : U) = g (toLp 2 ![0, (v : U)])) :
    sphereMul η huniv g ![V₀, V₁] W hW
        (Fin.cons x (Fin.cons (η.map V₁ (OnePoint.some v, OnePoint.some 0)) finZeroElim)) =
      R.A.obj.structureMap _ W hle
        (LSpectrum.act R (g.permRight (Equiv.swap 0 1)).restrictSecond V₀ x, OnePoint.some b) := by
  have e : (mapIsometry g.toLinearIsometry (pair V₀ V₁)).1 = W.1 := hW.symm
  refine (congrArg (fun z => R.A.obj.structureMap _ W (map_pair_le g hW.ge) (z, OnePoint.some 0))
    (productHom_unit_right η huniv hη g v V₀ (hle.trans e.ge) ⟨b, e.symm ▸ b.2.1, b.2.2⟩
      hb x)).trans ?_
  refine (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
  exact congrArg (fun c => R.A.obj.structureMap _ W _ (_, OnePoint.some c))
    (Subtype.ext (add_zero (b : U)))

/-- Equal second points at equal levels give equal products. -/
theorem productHom_heq {g g' : Iso2 U} (eg : g = g') {V₁ V₁' : allLevels U} (e₁ : V₁ = V₁')
    {z : R.A.obj.space V₁} {z' : R.A.obj.space V₁'} (hz : z ≍ z') (V : allLevels U)
    (x : R.A.obj.space V) :
    (productHom η huniv g z).hom.map V x ≍ (productHom η huniv g' z').hom.map V x := by
  subst eg e₁
  cases eq_of_heq hz
  rfl

end FoundationalLemmas.SAlgebra
