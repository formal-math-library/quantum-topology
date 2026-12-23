/-
Linear forms with the class of a chart of an obstruction theory agree near the chart.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Degree
import Canon.Lemmas.GromovWitten.VirtualClass.WeightVector

/-!
# Forms with the class of a chart

A linear form that has the class of a chart of an obstruction theory has a determined value at every
class with support at the points of the chart that extends to the deformations.  Such an extension
exists when the class is a product with the class of the zeros of finitely many equivariant
functions.

## Main results

* `GromovWitten.ObstructionChart.HasClass.exists_polynomial`: the value at such a class.
* `GromovWitten.ObstructionChart.HasClass.apply_eq`: two forms with the class of a chart agree.
* `GromovWitten.ObstructionChart.exists_extension`: the extension to the deformations.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon StableMappingClass.Moduli
  Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- **Equivariant homotopies** give homotopies of the homotopy quotients. -/
theorem homotopic_homotopyQuotientMap {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
    [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P] [MulAction (Unit → ℂˣ) P']
    {f f' : C(P, P')} (H : f.Homotopy f') (hH : ∀ s (t : Unit → ℂˣ) x, H (s, t • x) = t • H (s, x))
    (hf : ∀ (t : Unit → ℂˣ) x, f (t • x) = t • f x)
    (hf' : ∀ (t : Unit → ℂˣ) x, f' (t • x) = t • f' x) :
    (homotopyQuotientMap id f hf).Homotopic (homotopyQuotientMap id f' hf') := by
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
      (toHomotopyQuotient (ι := Unit) (P := P))) :=
    IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_toOrbitSpace _)
  let F : unitInterval × HomotopyQuotient Unit P → HomotopyQuotient Unit P' := fun p =>
    Quotient.map' (fun a : P × (Unit → NonzeroSeq) => (H (p.1, a.1), a.2)) (fun a b hab => by
      obtain ⟨t, rfl⟩ := hab
      exact ⟨t, Prod.ext (hH p.1 t.1 b.1).symm rfl⟩) p.2
  have hF : Continuous F := hq.isQuotientMap.continuous_iff.2 (toHomotopyQuotient.continuous.comp
    (f := fun p : unitInterval × P × (Unit → NonzeroSeq) => (H (p.1, p.2.1), p.2.2)) (by fun_prop))
  refine ⟨⟨⟨F, hF⟩, fun u => ?_, fun u => ?_⟩⟩ <;> obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective u
  · exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := P') (y, e)) (H.apply_zero x)
  · exact congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := P') (y, e)) (H.apply_one x)

/-- A coboundary of a cochain that vanishes on two sets. -/
theorem mem_relativeCoboundaries_of_triad {X : Type} [TopologicalSpace X] {S T : Set X} :
    ∀ {n : ℕ} {φ : singularCochain X ℂ n}, φ ∈ triadCoboundaries ℂ X ℂ S T n →
      φ ∈ relativeCoboundaries ℂ X ℂ T n
  | 0, _, h => h
  | _ + 1, _, h => Submodule.map_mono inf_le_right h

namespace ObstructionChart

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}
  {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)}

/-- The zeros of the section near the zero vectors contract to them, when they do so by scalars. -/
theorem borelZero_comp_homotopic {K : ObstructionChart aut chart i}
    (hK : ∀ s : unitInterval, ∀ x ∈ K.domain, K.deformations.scale ((s : ℝ) : ℂ) x ∈ K.domain)
    (hs : ∀ t s x, K.action.act t (K.deformations.scale s x) =
      K.deformations.scale s (K.action.act t x)) :
    (K.borelZero.comp (K.action.borelProj.comp K.borelInclusion)).Homotopic (.id _) := by
  let f : C(K.domain, K.domain) := ⟨fun x => ⟨K.deformations.zero (K.deformations.proj x.1),
    K.zero_mem _⟩, ((map_continuous K.deformations.zero).comp ((map_continuous
      K.deformations.proj).comp continuous_subtype_val)).subtype_mk _⟩
  have hf : ∀ (t : Unit → ℂˣ) x, f (t • x) = t • f x := fun t x => Subtype.ext
    ((congrArg K.deformations.zero (K.action.proj_act (t ()) x.1)).trans
      (K.action.act_zero (t ()) _).symm)
  let H : f.Homotopy (.id _) :=
    { toFun := fun p => ⟨K.deformations.scale ((p.1 : ℝ) : ℂ) p.2.1, hK p.1 _ p.2.2⟩
      continuous_toFun := Continuous.subtype_mk (K.deformations.continuous_scale.comp
        (f := fun p : unitInterval × K.domain => (((p.1 : ℝ) : ℂ), p.2.1)) (by fun_prop)) _
      map_zero_left := fun x => Subtype.ext ((congrArg (K.deformations.scale · x.1)
        Complex.ofReal_zero).trans (K.deformations.zero_scale x.1))
      map_one_left := fun x => Subtype.ext ((congrArg (K.deformations.scale · x.1)
        Complex.ofReal_one).trans (K.deformations.one_scale x.1)) }
  have h := homotopic_homotopyQuotientMap H (fun s t x => Subtype.ext (hs (t ()) _ x.1).symm) hf
    fun _ _ => rfl
  convert h using 1
  · exact homotopyQuotient_ext fun _ => rfl
  · exact homotopyQuotient_ext fun _ => rfl

variable {K : ObstructionChart aut chart i}

/-- Cochains with support where a chart has no objects. -/
theorem map_borelToSpace_eq_zero {F : Set M} (h : ∀ x : K.domain, K.toSpace x ∉ F) {k : ℕ}
    {y : singularCochain (HomotopyQuotient Unit M) ℂ k}
    (hy : y ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ F}) k) :
    singularCochainMap ℂ ℂ k K.borelToSpace y = 0 := by
  have h1 : MapsTo K.borelToSpace univ (toHomotopyQuotient '' {p | p.1 ∉ F}) := fun z _ => by
    obtain ⟨⟨x, u⟩, rfl⟩ := Quotient.mk_surjective z
    exact ⟨(K.toSpace x, fun i => seqPow K.power (u i)), h x, rfl⟩
  exact funext fun σ => mem_relativeCochains_iff_forall.1
    (singularCochainMap_mem_relativeCochains_of_mapsTo ℂ ℂ _ _ h1 hy) σ fun _ => mem_univ _

variable {N : ℕ} {κ : Fin N → ℤ}
  {Q : C(K.action.Space, WeightVector κ)}

/-- Functions that are zero at the zero vectors alone, on the zeros of the section. -/
theorem mapsTo_borelInclusion (hQ : ∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x)
    (hQ0 : ∀ x, K.toFun x ∈ range K.obstructions.zero →
      (Q x = 0 ↔ x ∈ range K.deformations.zero)) :
    MapsTo ((homotopyQuotientMap id Q hQ).comp K.borelInclusion)
      (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) (WeightVector.offOrigin κ) := by
  intro z hz
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨U, -, hU⟩ := K.exists_isOpen
  exact (WeightVector.toHomotopyQuotient_mem_offOrigin (p := (Q p.1.1, p.2))).2 fun h => hz
    ((K.action.toHomotopyQuotient_mem_range (p.1.1, p.2)).2 ((hQ0 _ ((hU _).1 p.1.2).2).1 h))

/-- **The extension to the deformations** of a product with the class of the zeros of finitely many
equivariant functions. -/
theorem exists_extension (hQ : ∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x)
    (hQ0 : ∀ x, K.toFun x ∈ range K.obstructions.zero →
      (Q x = 0 ↔ x ∈ range K.deformations.zero))
    (hK : ∀ s : unitInterval, ∀ x ∈ K.domain, K.deformations.scale ((s : ℝ) : ℂ) x ∈ K.domain)
    (hs : ∀ t s x, K.action.act t (K.deformations.scale s x) =
      K.deformations.scale s (K.action.act t x)) {n k : ℕ} (hk : n + 2 * N = k)
    {α : singularCochain (HomotopyQuotient Unit M) ℂ n}
    (hα : α ∈ singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ n)
    {θ : singularCochain (HomotopyQuotient Unit (WeightVector κ)) ℂ (2 * N)}
    (hθ : θ ∈ relativeCocycles ℂ _ ℂ (WeightVector.offOrigin κ) (2 * N))
    {x : singularCochain (HomotopyQuotient Unit M) ℂ k}
    (hx : cochainCupAux (LinearMap.mul ℂ ℂ) n (2 * N) k
        (singularCochainMap ℂ ℂ n K.borelToSpace α)
        (singularCochainMap ℂ ℂ _ ((homotopyQuotientMap id Q hQ).comp K.borelInclusion) θ) -
      singularCochainMap ℂ ℂ k K.borelToSpace x ∈
        relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k) :
    ∃ (w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k) (S : Set _), IsOpen S ∧
      S ∪ K.nonzeros = (range K.action.borelZero)ᶜ ∧ w ∈ relativeCocycles ℂ _ ℂ S k ∧
        singularCochainMap ℂ ℂ k K.borelInclusion w - singularCochainMap ℂ ℂ k K.borelToSpace x ∈
          relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k := by
  let q := homotopyQuotientMap id Q hQ
  let α' := singularCochainMap ℂ ℂ n K.borelToSpace α
  have hα' : α' ∈ singularCocyclesB ℂ _ ℂ n := (singularCocycleMap ℂ ℂ n K.borelToSpace ⟨α, hα⟩).2
  let β := singularCochainMap ℂ ℂ n K.action.borelProj (singularCochainMap ℂ ℂ n K.borelZero α')
  have hβ : β ∈ singularCocyclesB ℂ _ ℂ n := (singularCocycleMap ℂ ℂ n K.action.borelProj
    (singularCocycleMap ℂ ℂ n K.borelZero ⟨α', hα'⟩)).2
  have hq (p) : toHomotopyQuotient p ∈ q ⁻¹' WeightVector.offOrigin κ ↔ Q p.1 ≠ 0 :=
    WeightVector.toHomotopyQuotient_mem_offOrigin (p := (Q p.1, p.2))
  refine ⟨cochainCupAux (LinearMap.mul ℂ ℂ) n (2 * N) k β (singularCochainMap ℂ ℂ _ q θ),
    q ⁻¹' WeightVector.offOrigin κ, IsOpen.preimage q.continuous
      ((isOpenQuotientMap_toOrbitSpace _).isOpenMap _
        ((isOpen_compl_singleton (x := (0 : Fin N → ℂ))).preimage continuous_fst)), ?_,
    cup_mem_relativeCocycles hβ (map_mem_relativeCocycles (mapsTo_preimage q _) hθ) hk, ?_⟩
  · refine Set.ext fun z => ?_
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    have h2 : toHomotopyQuotient p ∈ K.nonzeros ↔ K.toFun p.1 ∉ range K.obstructions.zero :=
      (K.obstructionAction.toHomotopyQuotient_mem_range (K.toFun p.1, p.2)).not
    refine (or_congr (hq p) h2).trans
      (Iff.trans ?_ (K.action.toHomotopyQuotient_mem_range p).not.symm)
    have h3 := hQ0 p.1
    have h4 : p.1 ∈ range K.deformations.zero → K.toFun p.1 ∈ range K.obstructions.zero :=
      fun ⟨b, hb⟩ => ⟨b, hb ▸ (K.toFun_zero b).symm⟩
    tauto
  · have h1 : singularCochainMap ℂ ℂ n K.borelInclusion β - α' ∈
        relativeCoboundaries ℂ _ ℂ ∅ n := by
      have h : singularCochainMap ℂ ℂ n (K.borelZero.comp (K.action.borelProj.comp
          K.borelInclusion)) α' - singularCochainMap ℂ ℂ n (.id _) α' ∈
            relativeCoboundaries ℂ _ ℂ ∅ n :=
        mem_singularCoboundariesB_iff.1 (singularCohomologyB.mk_eq_mk_iff.1
          (singularCohomologyB.map_apply_eq_of_homotopic n (K.borelZero_comp_homotopic hK hs)
            (Submodule.Quotient.mk ⟨α', hα'⟩ : singularCohomologyB ℂ _ ℂ n)))
      rwa [singularCochainMap_comp, singularCochainMap_comp, singularCochainMap_id] at h
    have h2 := mem_relativeCoboundaries_of_triad (cup_mem_triadCoboundaries_left h1
      (map_mem_relativeCocycles (mapsTo_borelInclusion hQ hQ0) hθ) hk)
    have h3 := Submodule.add_mem _ h2 hx
    rw [map_sub, LinearMap.sub_apply, sub_add_sub_cancel, singularCochainMap_comp] at h3
    rwa [singularCochainMap_cochainCupAux]

/-! ### Agreement -/

/-- The objects which are not points of the chart come from the vectors which are not zero. -/
theorem preimage_borelToSpace [T2Space B] :
    K.borelToSpace ⁻¹' (toHomotopyQuotient '' {p : M × _ | p.1 ∉ range i}) =
      K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ := by
  ext z
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  refine (toHomotopyQuotient_mem_image_notMem (F := range i)
    (p := (K.toSpace p.1, fun j => seqPow K.power (p.2 j))) fun t => ?_).trans (not_congr
      (Iff.trans ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, ?_⟩⟩
        (K.action.toHomotopyQuotient_mem_range (p.1.1, p.2)).symm))
  · rintro _ ⟨b, rfl⟩
    exact K.smul_apply t b
  · exact K.mem_range_zero_of_toSpace fun t =>
      (congrArg (t • ·) hb.symm).trans ((K.smul_apply t b).trans hb)
  · exact (K.toSpace_zero b).symm.trans (congrArg K.toSpace (Subtype.ext hb))

/-- The chart describes the objects near its points. -/
theorem union_range_borelToSpace :
    toHomotopyQuotient '' {p : M × _ | p.1 ∉ range i} ∪ range K.borelToSpace = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨⟨m, u⟩, rfl⟩ := Quotient.mk_surjective z
  refine (em' (m ∈ range i)).imp (fun h => mem_image_of_mem _ h) ?_
  rintro ⟨b, rfl⟩
  choose v hv using fun j => surjective_seqPow K.power_pos (u j)
  exact ⟨toHomotopyQuotient (⟨_, K.zero_mem b⟩, v), congrArg toHomotopyQuotient
    (Prod.ext (K.toSpace_zero b) (funext hv))⟩

variable [T2Space M] [ContinuousConstSMul (Unit → ℂˣ) M] [CompactSpace B] [T2Space B] [Nonempty B]
  {weight : B → ℕ} {hB : IsOrbifoldAtlas weight chart}
  {c c' : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The value of a linear form with the class of a chart** at a class with support at the points
of the chart that extends to the deformations. -/
theorem HasClass.exists_polynomial (hc : K.HasClass hB c) {k l : ℕ}
    (hl : k + 2 * K.obstructionRank = l + 2 * K.rank)
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k)
    {w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k}
    {S : Set (HomotopyQuotient Unit K.action.Space)} (hS : IsOpen S)
    (hSK : S ∪ K.nonzeros = (range K.action.borelZero)ᶜ) (hw : w ∈ relativeCocycles ℂ _ ℂ S k)
    (hwx : singularCochainMap ℂ ℂ k K.borelInclusion w -
      singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
        relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k)
    {b : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ l}
    (hb : IsCup S K.nonzeros w (singularCochainMap ℂ ℂ (2 * K.obstructionRank) K.borelMap
        K.obstructionAction.thomCochain)
      (cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * K.rank) (k + 2 * K.obstructionRank)
        (singularCochainMap ℂ ℂ l K.action.borelProj b.1) K.action.thomCochain)) :
    ∃ p : ℂ[X], c (ComplexCohomology.of k (Submodule.Quotient.mk x)) = p.toLaurent ∧
      p.comp (C (K.power : ℂ) * X) = (K.degree : ℂ)⁻¹ • coeffForm hB.integral
        (toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b))) := by
  have hU : IsOpen (toHomotopyQuotient (ι := Unit) '' {p : M × _ | p.1 ∉ range i}) :=
    (isOpenQuotientMap_toOrbitSpace _).isOpenMap _
      ((isCompact_range i.continuous).isClosed.isOpen_compl.preimage continuous_fst)
  have hz : range K.action.borelZero ⊆ range K.borelInclusion := by
    rw [← K.borelInclusion_comp_borelZero]
    exact fun _ ⟨b, hb⟩ => ⟨K.borelZero b, hb⟩
  refine hc x w b _ S hl hU K.union_range_borelToSpace hx hS ?_ hw
    (K.preimage_borelToSpace ▸ hwx) hb
  rw [hSK, K.preimage_borelToSpace, compl_compl, preimage_compl, compl_compl,
    image_preimage_eq_of_subset hz]

/-- **Two linear forms with the class of a chart agree** at every class with support at the points
of the chart that extends to the deformations. -/
theorem HasClass.apply_eq (hc : K.HasClass hB c) (hc' : K.HasClass hB c') {k : ℕ}
    (hk : 2 * K.rank ≤ k + 2 * K.obstructionRank)
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k)
    {w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k}
    {S : Set (HomotopyQuotient Unit K.action.Space)} (hS : IsOpen S)
    (hSK : S ∪ K.nonzeros = (range K.action.borelZero)ᶜ) (hw : w ∈ relativeCocycles ℂ _ ℂ S k)
    (hwx : singularCochainMap ℂ ℂ k K.borelInclusion w -
      singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
        relativeCoboundaries ℂ _ ℂ (K.borelInclusion ⁻¹' (range K.action.borelZero)ᶜ) k) :
    c (ComplexCohomology.of k (Submodule.Quotient.mk x)) =
      c' (ComplexCohomology.of k (Submodule.Quotient.mk x)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hk
  have hK : IsOpen K.nonzeros :=
    K.obstructionAction.isOpen_compl_borelZero.preimage (map_continuous _)
  obtain ⟨χ, hχ, hcup⟩ := exists_isCup hS hK hSK hw (map_mem_relativeCocycles
    (mapsTo_preimage K.borelMap _) K.obstructionAction.thomCochain_mem) rfl
  obtain ⟨b, hb⟩ := K.action.exists_cup hl.symm hχ
  have h := hcup.congr_right hb (subset_union_left.trans hSK.subset)
    (subset_union_right.trans hSK.subset)
  obtain ⟨p, hp, hp'⟩ := hc.exists_polynomial hl hx hS hSK hw hwx h
  obtain ⟨q, hq, hq'⟩ := hc'.exists_polynomial hl hx hS hSK hw hwx h
  rw [hp, hq]
  refine congrArg _ (ext fun n => ?_)
  have h1 := congrArg (fun p => p.coeff n) (hp'.trans hq'.symm)
  simp only [comp_C_mul_X_coeff] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 K.power_pos.ne')) h1

/-- **An isolated chart**: two linear forms with the class of a chart agree there if only the zero
vectors are zeros of the section. -/
theorem HasClass.apply_eq_of_forall_mem (hc : K.HasClass hB c) (hc' : K.HasClass hB c')
    (h0 : ∀ x, K.toFun x ∈ range K.obstructions.zero → x ∈ range K.deformations.zero)
    (hK : ∀ s : unitInterval, ∀ x ∈ K.domain, K.deformations.scale ((s : ℝ) : ℂ) x ∈ K.domain)
    (hs : ∀ t s x, K.action.act t (K.deformations.scale s x) =
      K.deformations.scale s (K.action.act t x)) (hr : K.rank ≤ K.obstructionRank) {k : ℕ}
    {x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ (toHomotopyQuotient '' {p | p.1 ∉ range i}) k) :
    c (ComplexCohomology.of k (Submodule.Quotient.mk x)) =
      c' (ComplexCohomology.of k (Submodule.Quotient.mk x)) := by
  let Q : C(K.action.Space, WeightVector (Fin.elim0 : Fin 0 → ℤ)) :=
    ⟨fun _ => (0 : Fin 0 → ℂ), continuous_const⟩
  have hQ : ∀ (t : Unit → ℂˣ) x, Q (t • x) = t • Q x := fun t x => funext fun i => i.elim0
  have h1 : cochainCupAux (LinearMap.mul ℂ ℂ) k (2 * 0) k
      (singularCochainMap ℂ ℂ k K.borelToSpace x.1)
        (singularCochainMap ℂ ℂ (2 * 0) ((homotopyQuotientMap id Q hQ).comp K.borelInclusion)
          (functionCochain ℂ fun _ => (1 : ℂ))) =
            singularCochainMap ℂ ℂ k K.borelToSpace x.1 := funext fun σ =>
    (cochainCup_const_right (LinearMap.mul ℂ ℂ) k _ 1 σ).trans (mul_one _)
  obtain ⟨w, S, hS, hSK, hw, hwx⟩ := exists_extension (x := x.1) hQ
    (fun x hx => iff_of_true rfl (h0 x hx)) hK hs (add_zero k) x.2
      (functionCochain_one_mem_relativeCocycles ℂ (eq_empty_of_forall_notMem
        fun _ ⟨p, hp, _⟩ => hp (funext fun i => i.elim0))) (by
          rw [h1, sub_self]
          exact Submodule.zero_mem _)
  exact hc.apply_eq hc' (by omega) hx hS hSK hw hwx

end ObstructionChart

end GromovWitten
