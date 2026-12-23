import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.SphereMotion.BraidHom
import Canon.Lemmas.ConfigurationSpace.Covering

/-!
# Half twists of the marked sphere and half twists of configurations

A loop of `n`-point subsets of the plane drags the plane along. The end of such an isotopy of the
sphere is determined by the class of the loop, up to isotopies that fix `∞` and preserve the marked
points. This gives a homomorphism from the fundamental group of the configurations, the official
braid group, to the mapping classes of the marked sphere. It carries the official half twists
`Braid.halfTwistClass i` to the classes `Braid.SphereMotion.letterClass true i` of a proof of the
library, whose marked points are `0, …, n - 1` in place of `1, …, n`.

## Main definitions

* `Published3.Links.SpherePush.Carries A γ`: the isotopy `A` carries the marked points along `γ`.
* `Published3.Links.SpherePush.pushHom n`: the homomorphism.

## Main results

* `Published3.Links.SpherePush.eq_pushHom`: it is the only one with its values on loops.
* `Published3.Links.SpherePush.letterClass_eq`: the half twists correspond.
-/

open Set Topology OnePoint ConfigurationSpace MulOpposite Braid Braid.SphereMotion
open scoped unitInterval

noncomputable section

namespace Published3.Links.SpherePush

variable {n : ℕ}

/-- The isotopy `A` of the sphere carries the points `0, …, n - 1` along the loop `γ` of sets of
`n` points, moved by `-1`: it starts at the identity, it fixes `∞`, and at the time `t` it maps the
set `{0, …, n - 1}` onto the set of the `z` with `z + 1` in `γ t`. -/
structure Carries (A : I → OnePoint ℂ ≃ₜ OnePoint ℂ) (γ : Path (planeBase n) (planeBase n)) :
    Prop where
  /-- The family is jointly continuous. -/
  continuous : Continuous fun p : I × OnePoint ℂ => A p.1 p.2
  /-- The family starts at the identity. -/
  zero : A 0 = 1
  /-- Every stage fixes `∞`. -/
  infty : ∀ t, A t ∞ = ∞
  /-- The points move along the loop. -/
  image : ∀ t, A t '' (((↑) : ℂ → OnePoint ℂ) '' natPoints n) =
    ((↑) : ℂ → OnePoint ℂ) '' {z | (z + 1, t) ∈ loopGraph γ}

/-- Labelled configurations moved by `1`. -/
def shift : Tuples n ≃ₜ TopCat.configurationSpace (Fin n) ℂ where
  toFun q := ⟨fun k => q.1 k + 1, fun _ _ h => q.2 (add_right_cancel h)⟩
  invFun q := ⟨fun k => q.1 k - 1, fun _ _ h => q.2 (sub_left_injective h)⟩
  left_inv _ := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)
  right_inv _ := Subtype.ext (funext fun _ => sub_add_cancel _ _)
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun k =>
    ((continuous_apply k).comp continuous_subtype_val).add continuous_const
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun k =>
    (UnorderedConfigurationSpace.continuous_entry k).sub continuous_const)

/-- The points `0, …, n - 1` go to `1, …, n`. -/
theorem shift_natConf (β : Equiv.Perm (Fin n)) :
    shift (natConf β) = UnorderedConfigurationSpace.permute β (orderedBase n) :=
  Subtype.ext (funext fun k => by
    show (natConf β).1 k + 1 = slot (β k)
    rw [natConf_apply, slot])

/-- Two labelled configurations with the same set of points differ by the labels. -/
theorem mk_eq_mk_of_range_eq {w w' : TopCat.configurationSpace (Fin n) ℂ}
    (h : range w.1 = range w'.1) :
    UnorderedConfigurationSpace.mk w = UnorderedConfigurationSpace.mk w' :=
  UnorderedConfigurationSpace.mk_eq_mk_iff.2
    ⟨(Equiv.ofInjective _ w'.2).trans
        ((Equiv.setCongr h.symm).trans (Equiv.ofInjective _ w.2).symm),
      funext fun k => by simp [Equiv.apply_ofInjective_symm]⟩

/-- The points of a loop of configurations at a time. -/
theorem mem_loopGraph {γ : Path (planeBase n) (planeBase n)} {t : I}
    {w : TopCat.configurationSpace (Fin n) ℂ} (h : UnorderedConfigurationSpace.mk w = γ t) {z : ℂ} :
    (z, t) ∈ loopGraph γ ↔ z ∈ range w.1 := by
  show z ∈ UnorderedConfigurationSpace.descend (fun w => range w.1)
    (fun τ w => τ.surjective.range_comp w.1) (γ t) ↔ _
  rw [← h]
  rfl

/-- Two loops with the same points at two times. -/
theorem setOf_loopGraph_congr {γ γ' : Path (planeBase n) (planeBase n)} {s t : I} (h : γ s = γ' t) :
    {z : ℂ | (z + 1, s) ∈ loopGraph γ} = {z | (z + 1, t) ∈ loopGraph γ'} := by
  obtain ⟨w, hw⟩ := UnorderedConfigurationSpace.mk_surjective (γ s)
  exact ext fun z => (mem_loopGraph hw).trans (mem_loopGraph (hw.trans h)).symm

/-- The tracks of the points `0, …, n - 1` under an isotopy that carries them along `γ`: a path of
labelled configurations over `γ`. -/
theorem Carries.exists_track {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ}
    {γ : Path (planeBase n) (planeBase n)} (hA : Carries A γ) :
    ∃ (β : Equiv.Perm (Fin n)) (δ : Path (natConf 1) (natConf β)), Follows A δ ∧
      ∀ t, UnorderedConfigurationSpace.mk (shift (δ t)) = γ t := by
  have hne : ∀ t (k : Fin n), A t ((k.val : ℂ) : OnePoint ℂ) ≠ ∞ := fun t k he =>
    coe_ne_infty _ ((A t).injective (he.trans (hA.infty t).symm))
  choose e he using fun t k => ne_infty_iff_exists.1 (hne t k)
  let δ : I → Tuples n := fun t => ⟨e t, fun k l hkl => Fin.val_injective <|
    Nat.cast_injective (R := ℂ) <| coe_injective <| (A t).injective <| by rw [← he, ← he, hkl]⟩
  have hδ : Continuous δ := continuous_induced_rng.2 (continuous_pi fun k =>
    isOpenEmbedding_coe.isInducing.continuous_iff.2
      ((hA.continuous.comp (Continuous.prodMk_left _)).congr fun t => (he t k).symm))
  have hmk : ∀ t, UnorderedConfigurationSpace.mk (shift (δ t)) = γ t := fun t => by
    obtain ⟨w, hw⟩ := UnorderedConfigurationSpace.mk_surjective (γ t)
    rw [← hw]
    refine mk_eq_mk_of_range_eq ?_
    have h1 : range (e t) = {z | (z + 1, t) ∈ loopGraph γ} := by
      refine coe_injective.image_injective ?_
      rw [← hA.image, natPoints, ← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun k => he t k)
    have h2 : range (shift (δ t)).1 = (fun z => z + 1) '' range (e t) :=
      range_comp (fun z => z + 1) (e t)
    rw [h2, h1]
    ext z
    simp only [mem_loopGraph hw, mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨z - 1, by rwa [sub_add_cancel], sub_add_cancel _ _⟩⟩
  obtain ⟨β, hβ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1
    ((hmk 1).trans γ.target : _ = UnorderedConfigurationSpace.mk (orderedBase n)).symm
  refine ⟨β, ⟨⟨δ, hδ⟩, ?_, ?_⟩, ⟨hA.continuous, hA.zero, hA.infty, fun t k => ?_⟩, hmk⟩
  · refine Subtype.ext (funext fun k => coe_injective ?_)
    rw [natConf_apply]
    exact (he 0 k).trans (by rw [hA.zero]; rfl)
  · exact shift.injective (by rw [shift_natConf]; exact Subtype.ext hβ)
  · rw [natConf_apply]
    exact (he t k).symm

/-- An isotopy that follows a path of labelled configurations over `γ` carries the points
`0, …, n - 1` along `γ`. -/
theorem carries_of_follows {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ}
    {γ : Path (planeBase n) (planeBase n)} {β : Equiv.Perm (Fin n)}
    {δ : Path (natConf 1) (natConf β)} (hA : Follows A δ)
    (hδ : ∀ t, UnorderedConfigurationSpace.mk (shift (δ t)) = γ t) : Carries A γ := by
  refine ⟨hA.continuous, hA.zero, hA.infty, fun t => ?_⟩
  rw [← range_natConf 1, hA.image_range]
  refine congrArg _ (ext fun z => ?_)
  rw [mem_ofPred_eq, mem_loopGraph (hδ t)]
  exact exists_congr fun k => add_right_cancel_iff.symm

/-- Every loop of configurations carries the sphere along. -/
theorem exists_carries (γ : Path (planeBase n) (planeBase n)) :
    ∃ A : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Carries A γ := by
  have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
  obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts γ.toContinuousMap (orderedBase n) γ.source
  obtain ⟨β, hβ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1
    ((congrFun hΓ 1).trans γ.target : _ = UnorderedConfigurationSpace.mk (orderedBase n)).symm
  let δ : Path (natConf (n := n) 1) (natConf β) :=
    ⟨⟨fun t => shift.symm (Γ t), shift.symm.continuous.comp Γ.continuous⟩,
      shift.symm_apply_eq.2 (by rw [shift_natConf]; exact hΓ0),
      shift.symm_apply_eq.2 (by rw [shift_natConf]; exact Subtype.ext hβ)⟩
  obtain ⟨A, hA⟩ := exists_follows δ
  exact ⟨A, carries_of_follows hA fun t =>
    (congrArg _ (shift.apply_symm_apply (Γ t))).trans (congrFun hΓ t)⟩

namespace Carries

variable {A B : I → OnePoint ℂ ≃ₜ OnePoint ℂ} {γ γ' : Path (planeBase n) (planeBase n)}

/-- The end preserves the points `0, …, n - 1` and fixes `∞`. -/
theorem mem_planeGroup (hA : Carries A γ) : A 1 ∈ planeGroup (natPoints n) := by
  obtain ⟨β, δ, hδ, -⟩ := hA.exists_track
  exact hδ.mem_planeGroup (range_natConf 1) (range_natConf β)

/-- Isotopies that carry the points along homotopic loops have isotopic ends. -/
theorem isotopicThrough (hA : Carries A γ) (hB : Carries B γ') (h : γ.Homotopic γ') :
    Homeomorph.IsotopicThrough (planeGroup (natPoints n)) (A 1) (B 1) := by
  have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
  obtain ⟨α, δ, hδ, hγ⟩ := hA.exists_track
  obtain ⟨β, ε, hε, hγ'⟩ := hB.exists_track
  obtain ⟨H⟩ := h
  let s : C(Tuples n, TopCat.configurationSpace (Fin n) ℂ) := ⟨shift, shift.continuous⟩
  obtain ⟨K⟩ : (s.comp δ.toContinuousMap).HomotopicRel (s.comp ε.toContinuousMap) {0, 1} :=
    (cov.homotopicRel_iff_comp ⟨(0 : I), Or.inl rfl,
      congrArg shift (δ.source.trans ε.source.symm)⟩).2 ⟨{
        toFun := H
        continuous_toFun := H.continuous
        map_zero_left := fun t => (H.apply_zero t).trans (hγ t).symm
        map_one_left := fun t => (H.apply_one t).trans (hγ' t).symm
        prop' := fun s t ht => (H.eq_fst s ht).trans (hγ t).symm }⟩
  have h1 : δ 1 = ε 1 := shift.injective (K.fst_eq_snd (Or.inr rfl))
  rw [δ.target, ε.target] at h1
  obtain rfl : α = β := Equiv.ext fun k => Fin.val_injective <| Nat.cast_injective (R := ℂ) <| by
    rw [← natConf_apply, ← natConf_apply, h1]
  refine hδ.isotopicThrough_of_homotopic hε ⟨{
    toFun := fun p => shift.symm (K p)
    continuous_toFun := shift.symm.continuous.comp K.continuous
    map_zero_left := fun t => shift.symm_apply_eq.2 (K.apply_zero t)
    map_one_left := fun t => shift.symm_apply_eq.2 (K.apply_one t)
    prop' := fun s t ht => shift.symm_apply_eq.2 (K.eq_fst s ht) }⟩ (range_natConf 1)
    (range_natConf α)

/-- Carrying the points along two loops one after the other. -/
theorem trans (hA : Carries A γ) (hB : Carries B γ') :
    Carries (fun t : I => B (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) *
      A (projIcc 0 1 zero_le_one (2 * (t : ℝ)))) (γ.trans γ') := by
  have h1 : Continuous fun p : I × OnePoint ℂ => A (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) p.2 :=
    hA.continuous.comp
      (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)).prodMk continuous_snd)
  refine ⟨hB.continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
    (by fun_prop)).prodMk h1), ?_, fun t => ?_, fun t => ?_⟩
  · simp [hA.zero, hB.zero, projIcc_of_le_left (zero_le_one (α := ℝ)) (by norm_num : (-1 : ℝ) ≤ 0)]
  · show B _ (A _ ∞) = ∞
    rw [hA.infty, hB.infty]
  · show (B _ ∘ A _) '' _ = _
    rw [image_comp]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [projIcc_of_le_left zero_le_one (by linarith : 2 * (t : ℝ) - 1 ≤ 0),
        projIcc_of_mem zero_le_one
          (⟨by linarith [t.2.1], by linarith⟩ : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1),
        show B ⟨0, _⟩ = 1 from hB.zero, hA.image]
      refine (image_id _).trans (congrArg _ (setOf_loopGraph_congr ?_))
      rw [Path.trans_apply, dif_pos h]
    · rw [projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 2 * (t : ℝ)),
        projIcc_of_mem zero_le_one
          (⟨by linarith, by linarith [t.2.2]⟩ : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1),
        show A ⟨1, _⟩ = A 1 from rfl, (SphereMotion.mem_planeGroup.1 hA.mem_planeGroup).2,
        hB.image]
      refine congrArg _ (setOf_loopGraph_congr ?_)
      rw [Path.trans_apply, dif_neg h]

end Carries

/-- The class of the end of an isotopy that carries the points along a loop. -/
def endClass (n : ℕ) : Path.Homotopic.Quotient (planeBase n) (planeBase n) →
    ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n)) :=
  Quotient.lift (fun γ => QuotientGroup.mk ⟨_, (exists_carries γ).choose_spec.mem_planeGroup⟩)
    fun γ γ' h => Homeomorph.mk_eq_mk_iff_isotopicThrough.2
      ((exists_carries γ).choose_spec.isotopicThrough (exists_carries γ').choose_spec h)

/-- The class does not depend on the isotopy. -/
theorem endClass_mk {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ} {γ : Path (planeBase n) (planeBase n)}
    (hA : Carries A γ) : endClass n (.mk γ) = QuotientGroup.mk ⟨A 1, hA.mem_planeGroup⟩ :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough.2
    ((exists_carries γ).choose_spec.isotopicThrough hA (.refl γ))

/-- The homomorphism from the braid group, the fundamental group of the configurations of `n` points
of the plane, to the mapping classes of the sphere that fix `∞` and preserve `0, …, n - 1`: a loop
goes to the inverse of the end of an isotopy that carries the points along it. -/
def pushHom (n : ℕ) : ConfigBraidGroup n →*
    ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n)) :=
  MonoidHom.mk' (fun x => (endClass n x.unop)⁻¹) fun x y => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective x.unop
    obtain ⟨γ', hγ'⟩ := Path.Homotopic.Quotient.mk_surjective y.unop
    obtain ⟨A, hA⟩ := exists_carries γ
    obtain ⟨B, hB⟩ := exists_carries γ'
    rw [← mul_inv_rev, unop_mul, FundamentalGroup.mul_def, ← hγ, ← hγ',
      ← Path.Homotopic.Quotient.mk_trans, endClass_mk hA, endClass_mk hB, endClass_mk (hA.trans hB),
      ← QuotientGroup.mk_mul]
    refine congrArg (fun g => (QuotientGroup.mk g)⁻¹) (Subtype.ext ?_)
    simp [projIcc_of_right_le (zero_le_one (α := ℝ)) (by norm_num : (1 : ℝ) ≤ 2),
      show (2 : ℝ) - 1 = 1 by norm_num]

/-- A loop goes to the inverse of the end of an isotopy that carries the points along it. -/
theorem pushHom_apply {A : I → OnePoint ℂ ≃ₜ OnePoint ℂ} {γ : Path (planeBase n) (planeBase n)}
    (hA : Carries A γ) : pushHom n (op (FundamentalGroup.fromPath (.mk γ))) =
      (QuotientGroup.mk ⟨A 1, hA.mem_planeGroup⟩)⁻¹ :=
  congrArg Inv.inv (endClass_mk hA)

/-- There is no other homomorphism with these values. -/
theorem eq_pushHom (Φ : ConfigBraidGroup n →*
      ↥(planeGroup (natPoints n)) ⧸ Homeomorph.isotopicToOne (planeGroup (natPoints n)))
    (h : ∀ (γ : Path (planeBase n) (planeBase n)) (A : I → OnePoint ℂ ≃ₜ OnePoint ℂ)
      (hA : Carries A γ), Φ (op (FundamentalGroup.fromPath (.mk γ))) =
        (QuotientGroup.mk ⟨A 1, hA.mem_planeGroup⟩)⁻¹) : Φ = pushHom n := by
  ext x
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective x.unop
  obtain ⟨A, hA⟩ := exists_carries γ
  rw [← op_unop x, ← hγ]
  exact (h γ A hA).trans (pushHom_apply hA).symm

/-- The twist of the plane about the midpoint of two neighbouring points carries the points along
the half twist of configurations. -/
theorem carries_halfTwistLoop (i : Fin (n - 1)) :
    Carries (fun t : I => twistSphere (Straighten.centre (i, false)) (Real.pi * t))
      (halfTwistLoop i) := by
  refine carries_of_follows (follows_rotPath i true 1) fun t => congrArg _ (Subtype.ext <|
    funext fun k => ?_)
  have h : Straighten.twist (Straighten.centre (i, false)) (Real.pi * t) ((natConf 1).1 k) =
    (toPlane n (rotPath n i true 1 t)).1 k := coe_injective ((follows_rotPath i true 1).apply t k)
  rw [natConf_apply, Equiv.Perm.one_apply] at h
  refine (congrArg (· + 1) h.symm).trans ?_
  have hd : (k.val : ℂ) - Straighten.centre (i, false) = (((k.val : ℝ) - i - 1 / 2 : ℝ) : ℂ) := by
    rw [Straighten.centre]
    push_cast
    ring
  have hn : ‖(k.val : ℂ) - Straighten.centre (i, false)‖ = |(k.val : ℝ) - i - 1 / 2| := by
    rw [hd, Complex.norm_real, Real.norm_eq_abs]
  simp only [halfTwistPoints]
  split_ifs with h1 h2
  · rw [Straighten.twist_of_ge _ (by rw [hn, h1]; norm_num), hd, h1, Straighten.centre, slot]
    push_cast
    ring
  · rw [Straighten.twist_of_ge _ (by rw [hn, h2]; push_cast; norm_num), hd, h2, Straighten.centre,
      slot]
    push_cast
    ring
  · rw [Straighten.twist_of_le, slot]
    rw [hn, le_abs]
    rcases Nat.lt_or_ge k.val i.val with h | h
    · have h3 : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      right
      linarith
    · have h3 : (i.val : ℝ) + 2 ≤ k.val := by
        have : i.val + 2 ≤ k.val := by omega
        exact_mod_cast this
      left
      linarith

/-- **Half twists.** The homomorphism to the mapping classes of the marked sphere sends the official
class of the half twist `i` to the class of the clockwise half twist of the sphere about the same
points, the letter `(i, true)`; the class of the letter `(i, false)` is the inverse. -/
theorem letterClass_eq (i : Fin (n - 1)) :
    pushHom n (halfTwistClass i) = letterClass true i ∧
      pushHom n (halfTwistClass i)⁻¹ = letterClass false i := by
  have h : pushHom n (halfTwistClass i) = (letterClass false i)⁻¹ :=
    (pushHom_apply (carries_halfTwistLoop i)).trans
      (congrArg (fun g => (QuotientGroup.mk g)⁻¹) (Subtype.ext (twistSphere_one i true)))
  refine ⟨?_, by rw [map_inv, h, inv_inv]⟩
  rw [h, letterClass, letterClass, ← QuotientGroup.mk_inv]
  exact congrArg _ (Subtype.ext (letterSphere_not i false).symm)

end Published3.Links.SpherePush
