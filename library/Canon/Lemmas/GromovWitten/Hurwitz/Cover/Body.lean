/-
The covering of the plane less its critical values by a framed cover.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Basic
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.StableMappingClass.Moduli.Compact.BoundedCover

/-!
# The covering of a framed cover

Without the poles and the fibres over the critical values a framed cover is a connected covering
of the plane less the critical values.

## Main definitions

* `GromovWitten.FramedCover.body`, `GromovWitten.FramedCover.proj`: the covering.

## Main results

* `GromovWitten.FramedCover.isCoveringMap_proj`.
-/

open Set Function Metric Topology Filter
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {r n : ℕ} {b : Fin r → ℂ} {w : Fin n → ℕ}

namespace FramedCover

variable (C : FramedCover b w)

/-- The function has poles. -/
theorem order_pole_neg (i : Fin n) : RiemannSurface.order C.toFun (C.pole i) < 0 := by
  have := C.isSimpleCover.pos i
  rw [C.isSimpleCover.order_mark]
  exact_mod_cast (by omega : (-(w i : ℤ)) < 0)

/-- The function is holomorphic off the poles. -/
theorem mdifferentiableAt {x : C.carrier} (hx : x ∉ range C.pole) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.toFun x :=
  C.isSimpleCover.mdifferentiableAt x fun i hi => hx ⟨i, hi⟩

/-- The part of the surface over a compact set of the plane is compact. -/
theorem isCompact_preimage {K : Set ℂ} (hK : IsCompact K) :
    IsCompact ((range C.pole)ᶜ ∩ C.toFun ⁻¹' K) := by
  have h := isCompact_compl_inter_preimage (P := (finite_range C.pole).toFinset)
    (f := C.toFun) (fun x hx => C.mdifferentiableAt (by simpa using hx)) (by
      simpa using C.order_pole_neg) hK
  simpa using h

/-- The function is a local biholomorphism where its value is not critical. -/
theorem isLocalDiffeomorphAt {x : C.carrier} (hx : x ∉ range C.pole) (hb : C.toFun x ∉ range b) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω C.toFun x :=
  isLocalDiffeomorphAt_of_order_sub_eq_one
    (eventually_of_mem ((finite_range C.pole).isClosed.isOpen_compl.mem_nhds hx)
      fun _ hy => C.mdifferentiableAt hy)
    (C.isSimpleCover.order_eq_one x (fun i hi => hx ⟨i, hi⟩) fun j hj => hb ⟨j, by
      rw [← hj, C.apply_crit]⟩)

/-- The function takes each value at isolated points. -/
theorem eventually_ne {x : C.carrier} (hx : x ∉ range C.pole) :
    ∀ᶠ y in 𝓝[≠] x, C.toFun y ≠ C.toFun x := by
  obtain ⟨k, hk, hord⟩ : ∃ k : ℕ, k ≠ 0 ∧
      RiemannSurface.order (fun y => C.toFun y - C.toFun x) x = ((k : ℤ) : WithTop ℤ) := by
    by_cases hc : ∃ j, C.crit j = x
    · obtain ⟨j, rfl⟩ := hc
      exact ⟨2, two_ne_zero, C.isSimpleCover.order_crit j⟩
    · exact ⟨1, one_ne_zero, C.isSimpleCover.order_eq_one x (fun i hi => hx ⟨i, hi⟩)
        fun j hj => hc ⟨j, hj⟩⟩
  obtain ⟨e, -, hxe, -, he0, he⟩ := exists_coordinate_pow (O := (range C.pole)ᶜ)
    (finite_range C.pole).isClosed.isOpen_compl hx (fun _ hy => C.mdifferentiableAt hy) hk hord
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hxe), self_mem_nhdsWithin]
    with y hy hyx hfy
  rw [he y hy, add_eq_left] at hfy
  exact hyx (e.injOn hy hxe ((eq_zero_of_pow_eq_zero hfy).trans he0.symm))

/-- The points over the critical values are finitely many. -/
theorem finite_preimage_range : ((range C.pole)ᶜ ∩ C.toFun ⁻¹' range b).Finite := by
  refine (C.isCompact_preimage (finite_range b).isCompact).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro x hx
  rw [inf_principal_eq_bot]
  have h : (range b \ {C.toFun x})ᶜ ∈ 𝓝 (C.toFun x) :=
    ((finite_range b).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [C.eventually_ne hx.1,
    mem_nhdsWithin_of_mem_nhds ((C.mdifferentiableAt hx.1).continuousAt.preimage_mem_nhds h)]
    with y hy hy' hyb using hy' ⟨hyb.2, hy⟩

/-- The surface without the poles and the fibres over the critical values. -/
def body : TopologicalSpace.Opens C.carrier :=
  ⟨(range C.pole)ᶜ ∩ C.toFun ⁻¹' (range b)ᶜ, by
    have h := (C.isCompact_preimage (finite_range b).isCompact).isClosed.isOpen_compl.inter
      (finite_range C.pole).isClosed.isOpen_compl
    convert h using 1
    ext x
    simp
    tauto⟩

/-- The function on this part. -/
def proj (x : C.body) : ↥(range b)ᶜ := ⟨C.toFun x, x.2.2⟩

/-- The covering, as a map to the plane. -/
theorem isCoveringMapOn : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (fun x : C.body => C.toFun x) ∧
    IsCoveringMapOn (fun x : C.body => C.toFun x) (range b)ᶜ ∧
    ∀ z ∈ (range b)ᶜ, ((fun x : C.body => C.toFun x) ⁻¹' {z}).Finite :=
  isCoveringMapOn_of_isCompact_preimage (finite_range b).isClosed.isOpen_compl
    (fun _ hx hb => C.isLocalDiffeomorphAt hx hb) (fun _ _ hK => C.isCompact_preimage hK) rfl

/-- **The covering.** -/
theorem isCoveringMap_proj : IsCoveringMap C.proj := by
  let e : C.body ≃ₜ (fun x : C.body => C.toFun x) ⁻¹' (range b)ᶜ :=
    { toFun := fun x => ⟨x, x.2.2⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact C.isCoveringMapOn.2.1.isCoveringMap_restrictPreimage.comp_homeomorph e

instance : LocallyPathConnectedSpace C.body :=
  ChartedSpace.locallyPathConnectedSpace ℂ C.body

/-- All but finitely many points belong to the covering. -/
theorem finite_compl_body : (C.body : Set C.carrier)ᶜ.Finite := by
  refine ((finite_range C.pole).union C.finite_preimage_range).subset fun x hx => ?_
  by_contra h
  exact hx ⟨fun hx => h (Or.inl hx), fun hb => h (Or.inr ⟨fun hx => h (Or.inl hx), hb⟩)⟩

/-- The covering is dense in the surface. -/
theorem dense_body : Dense (C.body : Set C.carrier) := by
  have : ∀ x : C.carrier, (𝓝[≠] x).NeBot := fun x => (tendsto_chartAt_symm_punctured x).neBot
  rw [← compl_compl (C.body : Set C.carrier), compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finite C.finite_compl_body

/-- Finitely many points do not disconnect the surface. -/
instance : PathConnectedSpace C.body := by
  obtain ⟨x, hx⟩ := C.dense_body.nonempty
  refine isPathConnected_iff_pathConnectedSpace.1 ⟨x, hx, fun {y} hy => ?_⟩
  rw [← compl_compl (C.body : Set C.carrier)]
  exact Manifold.joinedIn_compl_finite (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) C.finite_compl_body (not_not.2 hx)
    (not_not.2 hy) (PreconnectedSpace.connectedComponent_eq_univ x ▸ mem_univ y)

end FramedCover

end GromovWitten
