/-
The differentials on isomorphic assembled maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PoleMap
import Canon.Lemmas.GromovWitten.FixedMaps.RegularCoordinates

/-!
# Differentials under isomorphisms of assembled maps

An isomorphism of stable maps pulls back the regular differentials with values in a line bundle of
the sphere.  If both maps are put together from curves and covers and the isomorphism respects the
parts, then the restrictions to the curves of the vertices go along, and on a cover that is turned
by `ζ` the coefficient of `z ^ r dz / z` is multiplied by `ζ ^ r`.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsIso.pullForms`: the pull-back.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.formCoordinates_pullForms`
* `GromovWitten.FixedMaps.IsAssembly.regularCoordinates_pullForms`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {g n d : ℕ} {f f' : StableMap g n d} {H : Biholomorph f.curve.carrier f'.curve.carrier}

theorem StableMap.nonempty_carrier (f : StableMap g n d) : Nonempty f.curve.carrier :=
  f.connected.toNonempty.map Quot.out

theorem StableMap.IsIso.mem_branches_iff (hH : f.IsIso f' H) {x : f.curve.carrier} :
    H.toEquiv x ∈ branches f'.curve.node ↔ x ∈ branches f.curve.node := by
  rw [FixedMaps.mem_branches_iff, FixedMaps.mem_branches_iff, ← hH.1, exists_mem_image]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Sym2.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => H.toEquiv.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

/-- The **pull-back of differentials** by an isomorphism of stable maps. -/
def StableMap.IsIso.pullForms (hH : f.IsIso f' H) (l : ℤ) :
    lineForms f'.curve.node f'.toFun l →ₗ[ℂ] lineForms f.curve.node f.toFun l :=
  ((LinearMap.pi fun b => pullForm H.toEquiv ∘ₗ LinearMap.proj b) ∘ₗ
    Submodule.subtype _).codRestrict _ fun θ => by
    have := f.nonempty_carrier
    have hd := H.mdifferentiable_toFun
    have ho : IsOpenEmbedding H.toEquiv := (biholHomeomorph H).isOpenEmbedding
    have hc := f'.mdifferentiable.continuous
    refine ⟨fun b => ?_, fun e z hz c hc' hcz => ?_, fun b k hk => ?_⟩
    · have h := pullForm_mem_formsOn ho hd (isClosed_formPoles f'.curve.node hc b).isOpen_compl
        (θ.2.1 b)
      have hset : H.toEquiv ⁻¹' (formPoles f'.curve.node f'.toFun b)ᶜ =
          (formPoles f.curve.node f.toFun b)ᶜ := ext fun x => not_congr (or_congr
        hH.mem_branches_iff (by rw [mem_preimage, mem_preimage, hH.2.2]))
      exact hset ▸ h
    · obtain ⟨D, -, hD⟩ := exists_pullForm_apply ho hd (e := e) (e' := ⟨_, chart_mem_atlas ℂ _⟩)
        (e.1.map_target hz) (mem_chart_source ℂ (H.toEquiv (e.1.symm z)))
      have h1 := θ.2.2.1 ⟨_, chart_mem_atlas ℂ (H.toEquiv (e.1.symm z))⟩ _ (mem_chart_target ℂ _) c
        hc' (by rwa [(chartAt ℂ _).left_inv (mem_chart_source ℂ _), hH.2.2])
      have h2 := hD (θ.2.1 false)
      have h3 := hD (θ.2.1 true)
      rw [e.1.right_inv hz] at h2 h3
      exact h2.trans (by rw [h1, mul_assoc, ← h3]; rfl)
    · exact (exists_opposite_residues θ.2 (hH.1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩ :
        s(H.toEquiv (f.curve.node k).1, H.toEquiv (f.curve.node k).2) ∈ f'.curve.nodePairs)
          (b := b) (by rwa [hH.2.2])).imp fun r h =>
        ⟨h.1.pullForm ho hd (θ.2.1 b), h.2.pullForm ho hd (θ.2.1 b)⟩

theorem StableMap.IsIso.coe_pullForms (hH : f.IsIso f' H) {l : ℤ}
    (θ : lineForms f'.curve.node f'.toFun l) (b : Bool) :
    (hH.pullForms l θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b =
      pullForm H.toEquiv ((θ : Bool → atlas ℂ f'.curve.carrier → ℂ → ℂ) b) :=
  rfl

end

namespace IsAssembly

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C C' : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f f' : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {i' : ∀ v, (C' v).carrier → f'.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {j' : Fin e → OnePoint ℂ → f'.curve.carrier} {l : ℤ}
  {H : Biholomorph f.curve.carrier f'.curve.carrier}

/-- **The restriction to the curve of a vertex** under an isomorphism. -/
theorem vertexForm_pullForms (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hH : f.IsIso f' H) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {φ : Biholomorph (C v).carrier (C' v).carrier}
    (hi : ∀ x, H.toEquiv (i v x) = i' v (φ.toEquiv x))
    (θ : lineForms f'.curve.node f'.toFun l) :
    (hA.vertexForm l hv (hH.pullForms l θ) : atlas ℂ (C v).carrier → ℂ → ℂ) =
      pullForm φ.toEquiv (hA'.vertexForm l hv θ : atlas ℂ (C' v).carrier → ℂ → ℂ) := by
  rw [hA.coe_vertexForm, hA'.coe_vertexForm, hH.coe_pullForms,
    ← pullForm_comp (i := H.toEquiv) (hA.curve v hv).1 H.mdifferentiable_toFun (θ.2.1 _),
    ← pullForm_comp (h := φ.toEquiv) φ.mdifferentiable_toFun (hA'.curve v hv).1 (θ.2.1 _)]
  exact congrArg (pullForm · _) (funext hi)

/-- **The residue at the end of a cover** under an isomorphism. -/
theorem endResidue_pullForms (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hH : f.IsIso f' H) {s : Fin e × Bool}
    (hs : H.toEquiv (j s.1 (endPoint s.2)) = j' s.1 (endPoint s.2))
    (θ : lineForms f'.curve.node f'.toFun l) :
    hA.endResidue l s (hH.pullForms l θ) = hA'.endResidue l s θ := by
  have := f.nonempty_carrier
  have h := hA'.hasSimpleResidue_endResidue θ s
  rw [← hs] at h
  exact (hA.hasSimpleResidue_endResidue _ s).unique
    (h.pullForm (biholHomeomorph H).isOpenEmbedding H.mdifferentiable_toFun (θ.2.1 _))

/-- **The restriction to a cover** under an isomorphism that turns it by `ζ`. -/
theorem formPolynomial_pullForms (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hH : f.IsIso f' H) {k : Fin e} {ζ : ℂ}
    (hj : ∀ z, H.toEquiv (j k z) = j' k (OnePoint.map (ζ * ·) z))
    (θ : lineForms f'.curve.node f'.toFun l) :
    hA.formPolynomial l k (hH.pullForms l θ) =
      (hA'.formPolynomial l k θ).comp (Polynomial.C ζ * Polynomial.X) := by
  have hζ : ζ ≠ 0 := by
    rintro rfl
    have h := (hA.cover k).2.1.injective (H.toEquiv.injective ((hj ((0 : ℂ) : OnePoint ℂ)).trans
      ((hj ((1 : ℂ) : OnePoint ℂ)).trans (by simp)).symm))
    exact zero_ne_one (OnePoint.coe_injective h)
  refine (hA.formPolynomial_eq_iff _ k).2 fun z hz => ?_
  have hz' : ∀ w : ℂ, w ∈ chartZero.target := fun w => by rw [chartZero_target]; trivial
  have h1 := (hA'.formPolynomial_eq_iff θ k).1 rfl _ (mul_ne_zero hζ hz)
  rw [pullForm_apply, indicator_of_mem (hz' _)] at h1
  rw [hH.coe_pullForms, ← pullForm_comp (i := H.toEquiv) (hA.cover k).1 H.mdifferentiable_toFun
    (θ.2.1 _), pullForm_apply, indicator_of_mem (hz' z)]
  refine (tensorAlong_comp (J := j' k ∘ chartZero.symm) (h := (ζ * ·))
    (isTensorAt_of_mem_formsOn (θ.2.1 _) _) (((hA'.cover k).1 _).comp _
      (mdifferentiableAt_atlas_symm chartZero_mem_atlas (hz' _)))
    (differentiableAt_id.const_mul ζ) (.of_forall fun w => hj w)).trans ?_
  rw [h1, deriv_const_mul_id', Polynomial.eval_comp]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zpow_one]
  field_simp

/-- **The coordinates of a differential under an isomorphism** that is given by isomorphisms `φ v`
on the curves of the vertices and turns the covers by `ζ k`. -/
theorem formCoordinates_pullForms (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j')
    (hH : f.IsIso f' H) {φ : ∀ v, Biholomorph (C v).carrier (C' v).carrier}
    (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) = i' v ((φ v).toEquiv x)) {ζ : Fin e → ℂ}
    (hj : ∀ k z, H.toEquiv (j k z) = j' k (OnePoint.map (ζ k * ·) z))
    (θ : lineForms f'.curve.node f'.toFun l) :
    (∀ v : {v // ¬ IsPoint Γ m v},
      ((hA.formCoordinates l (hH.pullForms l θ)).1 v : atlas ℂ (C v).carrier → ℂ → ℂ) =
        pullForm (φ v).toEquiv ((hA'.formCoordinates l θ).1 v : atlas ℂ (C' v).carrier → ℂ → ℂ)) ∧
    (∀ p, (hA.formCoordinates l (hH.pullForms l θ)).2.1 p = (hA'.formCoordinates l θ).2.1 p) ∧
    ∀ k r, (hA.formCoordinates l (hH.pullForms l θ)).2.2 k r =
      ζ k ^ (r : ℤ) * (hA'.formCoordinates l θ).2.2 k r := by
  refine ⟨fun v => hA.vertexForm_pullForms hA' hH v.2 (hi v v.2) θ, fun p =>
    hA.endResidue_pullForms hA' hH ?_ θ, fun k r => ?_⟩
  · rw [hj]
    cases p.1.1.2 <;> simp [endPoint]
  · refine (congrArg (fun p => Polynomial.coeff p (r : ℤ).toNat)
      (hA.formPolynomial_pullForms hA' hH (hj k) θ)).trans ?_
    rw [Polynomial.comp_C_mul_X_coeff, mul_comm, ← zpow_natCast,
      Int.toNat_of_nonneg (Finset.mem_Ioo.1 r.2).1.le]
    rfl

/-- **The regular differentials on the curves of the vertices** under an isomorphism. -/
theorem regularCoordinates_pullForms (hA : IsAssembly Γ m C f i j)
    (hA' : IsAssembly Γ m C' f' i' j') (hl : e = 0 ∨ l < 0) (hH : f.IsIso f' H)
    {v : {v // ¬ IsPoint Γ m v}} {φ : Biholomorph (C v).carrier (C' v).carrier}
    (hφ : IsNodalIso (C v) (C' v) φ) (hi : ∀ x, H.toEquiv (i v x) = i' v (φ.toEquiv x))
    (θ : lineForms f'.curve.node f'.toFun l) :
    regularMap φ hφ (hA.regularCoordinates hl (hH.pullForms l θ) v) =
      hA'.regularCoordinates hl θ v := by
  set A := hA.regularCoordinates hl (hH.pullForms l θ) v
  set B := hA'.regularCoordinates hl θ v
  set S := endMarks Γ m v (N v)
  have hA₁ := hA.toPoleForms_regularCoordinates hl (hH.pullForms l θ) v
  have hB₁ := hA'.toPoleForms_regularCoordinates hl θ v
  refine regularOneForms_ext_of_finite (S := branches (C' v).node ∪ (C' v).mark '' S)
    (((finite_range _).union (finite_range _)).union ((toFinite _).image _)) fun y hy => ?_
  have hy' : φ.toEquiv.symm y ∉ branches (C v).node ∪ (C v).mark '' S := by
    rintro (h | ⟨x, hx, h⟩)
    · exact hy (.inl (by simpa using hφ.mem_branches h))
    · exact hy (.inr ⟨x, hx, by rw [hφ.2, h, Equiv.apply_symm_apply]⟩)
  rw [coefficient_apply, coefficient_apply]
  refine congrArg (· * _) ?_
  have hE : (chartAt ℂ y).symm (chartAt ℂ y y) = y := (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h1 : pullForm φ.toEquiv.symm
      (hA.vertexForm l v.2 (hH.pullForms l θ) : atlas ℂ (C v).carrier → ℂ → ℂ) =
        hA'.vertexForm l v.2 θ := by
    rw [hA.vertexForm_pullForms hA' hH v.2 hi, ← pullForm_comp (h := φ.toEquiv.symm)
      (i := φ.toEquiv) φ.mdifferentiable_invFun φ.mdifferentiable_toFun
        (hA'.vertexForm l v.2 θ).2.1,
      Equiv.self_comp_symm, pullForm_id (hA'.vertexForm l v.2 θ).2.1]
  rw [coe_regularMap, ← toPoleForms_apply ((toFinite _).image _) B (by rwa [hE]), hB₁, ← h1, ← hA₁]
  refine pullForm_congr fun E hE' => (toPoleForms_apply _ A ?_).symm
  rwa [hE, E.1.left_inv (by rwa [hE] at hE')]

end IsAssembly

end GromovWitten.FixedMaps
