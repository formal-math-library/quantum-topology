/-
Jets of sections of the tangent bundle of the sphere at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AutFibre
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSections
import Canon.Lemmas.GromovWitten.FixedMaps.PlaceDegree
import Canon.Lemmas.GromovWitten.FixedMaps.SectionLimit

/-!
# Jets of sections at the vertices of a fixed map

Let a torus fix a stable map `f` to the sphere with the tangent bundle `T`.  At a vertex of the
graph of `f` a section of `f^*T` has a power series on every cover that ends there, and these have
one constant term.

## Main definitions

* `GromovWitten.FixedMaps.IsAssembly.sectionJets`: the power series at the ends of the covers.
* `GromovWitten.FixedMaps.freeOrder`: the number of automorphisms of the domain that move a vertex.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.exists_sectionJets_eq`: the terms of the degrees less than that
  of a cover are arbitrary, apart from the constant ones.
* `GromovWitten.FixedMaps.IsAssembly.sectionJets_eq_zero_iff`: those of the differential of `f`.
-/

open Filter Topology RiemannSurface Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open GromovWitten.TorusKnotBrane
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {t : ℂ}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)} {f : StableMap g (0 + 0) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- The **power series of a section** at the ends of the covers at the vertex `v`, in the coordinate
of the cover and in the frame of the tangent bundle that is defined at the vertex. -/
def IsAssembly.sectionJets (hA : IsAssembly Γ ![] C f i j) (v : Fin a ⊕ Fin b) :
    lineSections f.curve.node f.toFun 2 →ₗ[ℂ] Fin (slots Γ ![] v).length → ℕ → ℂ :=
  LinearMap.pi fun p => match (slots Γ ![] v)[p] with
    | .inl s => LinearMap.pi fun l =>
      Polynomial.lcoeff ℂ (if s.2 then 2 * Γ.degree s.1 - l else l) ∘ₗ hA.sectionPolynomial 2 s.1
    | .inr _ => 0

variable (Γ) in
/-- The number of infinitesimal automorphisms of the domain that move the vertex `v`: there is one
if a single cover ends there. -/
def freeOrder (v : Fin a ⊕ Fin b) : ℕ :=
  open scoped Classical in if IsPoint Γ ![] v ∧ (slots Γ ![] v).length = 1 then 1 else 0

/-- Ends of covers are listed in all places at a vertex. -/
theorem exists_slots_getElem_eq (v : Fin a ⊕ Fin b) (p : Fin (slots Γ ![] v).length) :
    ∃ k s, (slots Γ ![] v)[p] = .inl (k, s) ∧ slotVertex Γ ![] (.inl (k, s)) = v ∧
      placeDegree Γ v p = Γ.degree k := by
  obtain ⟨⟨k, s⟩, hs⟩ | ⟨y, -⟩ := Sum.exists.1 ⟨_, (rfl : (slots Γ ![] v)[p] = _)⟩
  · refine ⟨k, s, hs, mem_slots.1 (hs ▸ List.getElem_mem _), ?_⟩
    rw [placeDegree, List.getElem?_eq_some_iff.2 ⟨p.2, hs⟩]
  · exact y.elim0

namespace IsAssembly

variable (hA : IsAssembly Γ ![] C f i j)

private theorem sectionJets_apply {v : Fin a ⊕ Fin b} {p : Fin (slots Γ ![] v).length}
    {k : Fin e} {s : Bool} (hs : (slots Γ ![] v)[p] = .inl (k, s))
    (σ : lineSections f.curve.node f.toFun 2) (l : ℕ) : hA.sectionJets v σ p l =
      (hA.sectionPolynomial 2 k σ).coeff (if s then 2 * Γ.degree k - l else l) := by
  simp only [sectionJets, LinearMap.pi_apply]
  rw [hs]
  rfl

/-- The constant terms are the value at the vertex. -/
theorem sectionJets_zero (σ : lineSections f.curve.node f.toFun 2) (v : Fin a ⊕ Fin b)
    (p : Fin (slots Γ ![] v).length) : hA.sectionJets v σ p 0 = hA.sectionValue 2 v σ := by
  obtain ⟨k, s, hs, rfl, -⟩ := exists_slots_getElem_eq v p
  rw [hA.sectionJets_apply hs]
  cases s
  · exact hA.coeff_zero_sectionPolynomial σ k
  · exact hA.coeff_last_sectionPolynomial σ k (by simp)

/-- **The weights of the torus on the power series.** -/
theorem sectionJets_sectionAction {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (σ : lineSections f.curve.node f.toFun 2)
    (v : Fin a ⊕ Fin b) (p : Fin (slots Γ ![] v).length) {l : ℕ} (hl : l < placeDegree Γ v p) :
    hA.sectionJets v (sectionAction f.mdifferentiable hξ t 2 σ) p l =
      (if v.isRight then -1 else 1) * (t * (placeDegree Γ v p - l) / placeDegree Γ v p) *
        hA.sectionJets v σ p l := by
  obtain ⟨k, s, hs, rfl, hd⟩ := exists_slots_getElem_eq v p
  rw [hA.sectionJets_apply hs, hA.sectionJets_apply hs, coeff_sectionPolynomial_sectionAction,
    isRight_slotVertex, hd]
  rw [hd] at hl
  have h0 : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  congr 1
  cases s
  · simp only [Bool.false_eq_true, if_false]
    field_simp
  · simp only [if_true]
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring

/-- **Isomorphisms** respect the power series. -/
theorem sectionJets_pullSections {C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ ![] v)}
    {f' : StableMap g (0 + 0) d} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
    {j' : Fin e → OnePoint ℂ → f'.curve.carrier} (hA' : IsAssembly Γ ![] C' f' i' j')
    {H : Biholomorph f.curve.carrier f'.curve.carrier} (hH : f.IsIso f' H)
    (hj : ∀ k z, H.toEquiv (j k z) = j' k z) (σ : lineSections f'.curve.node f'.toFun 2)
    (v : Fin a ⊕ Fin b) : hA.sectionJets v (hH.pullSections 2 σ) = hA'.sectionJets v σ := by
  refine funext₂ fun p l => ?_
  obtain ⟨k, s, hs, -, -⟩ := exists_slots_getElem_eq v p
  rw [hA.sectionJets_apply hs, hA'.sectionJets_apply hs]
  refine congrArg (Polynomial.coeff · _) (Polynomial.funext fun z => ?_)
  rw [hA.eval_sectionPolynomial, hA'.eval_sectionPolynomial, ← hj]
  rfl

/-- The terms of the degrees less than that of a cover are **arbitrary**, apart from the constant
ones. -/
theorem exists_sectionJets_eq (x : ∀ v, Fin (slots Γ ![] v).length → ℕ → ℂ)
    (hx : ∀ v p q, x v p 0 = x v q 0) : ∃ σ : lineSections f.curve.node f.toFun 2,
      ∀ v (p : Fin (slots Γ ![] v).length), ∀ l < placeDegree Γ v p,
        hA.sectionJets v σ p l = x v p l := by
  choose P hP hP' using fun s : Fin e × Bool => exists_getElem?_slots (Γ := Γ) (m := ![]) (.inl s)
  let y (s : Fin e × Bool) : ℕ → ℂ := x _ ⟨P s, hP s⟩
  obtain ⟨σ, hσ⟩ := (hA.bijective_sectionCoordinates (l := 2) (.inr two_pos)).2
    (fun v => if h : 0 < (slots Γ ![] v).length then x v ⟨0, h⟩ 0 else 0, fun k r =>
      if (r : ℤ) < (Γ.degree k : ℕ) then y (k, false) (r : ℤ).toNat
        else y (k, true) (2 * Γ.degree k - (r : ℤ).toNat))
  refine ⟨σ, fun v p l hl => ?_⟩
  obtain rfl | h0 := l.eq_zero_or_pos
  · rw [hA.sectionJets_zero]
    refine (congrFun (congrArg Prod.fst hσ) v).trans ((dif_pos p.pos).trans (hx _ _ _))
  · obtain ⟨k, s, hs, rfl, hd⟩ := exists_slots_getElem_eq v p
    rw [hd] at hl
    obtain rfl : p = ⟨P (k, s), hP (k, s)⟩ := Fin.ext ((nodup_slots.getElem_inj_iff).1
      (hs.trans (List.getElem?_eq_some_iff.1 (hP' (k, s))).2.symm))
    rw [hA.sectionJets_apply hs]
    cases s
    · have h := congrFun (congrFun (congrArg Prod.snd hσ) k)
        ⟨l, Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
      exact h.trans ((if_pos (Nat.cast_lt.2 hl)).trans rfl)
    · have h := congrFun (congrFun (congrArg Prod.snd hσ) k)
        ⟨(2 * Γ.degree k - l : ℕ), Finset.mem_Ioo.2 ⟨by omega, by omega⟩⟩
      have hl' : 2 * (Γ.degree k : ℕ) - (2 * Γ.degree k - l) = l := by omega
      refine h.trans ((if_neg (Nat.cast_lt.not.2 ?_)).trans (congrArg (y (k, true)) ?_))
      · omega
      · rwa [Int.toNat_natCast]

/-- The polynomials of the differential of `f` at a vector field. -/
private theorem coeff_mapDifferential (v : vectorFieldsVanishing f.curve.specialSet) {k : Fin e}
    {α β γ : ℂ} (hv : tensorMap (-1) ((hA.cover k).2.1.toOpenPartialHomeomorph (j k)).symm v.1 =
      sphereField α β γ) (r : ℕ) : (hA.sectionPolynomial 2 k (mapDifferential f.mdifferentiable
        (branches_subset_specialSet f.curve) v)).coeff r =
      (if r + 1 = Γ.degree k then α else if r = Γ.degree k then β
        else if r = Γ.degree k + 1 then γ else 0) * (Γ.degree k : ℕ) := by
  have h : hA.sectionPolynomial 2 k (mapDifferential f.mdifferentiable
      (branches_subset_specialSet f.curve) v) =
        (.C α + .C β * .X + .C γ * .X ^ 2) * .X ^ ((Γ.degree k : ℕ) - 1) *
          .C ((Γ.degree k : ℕ) : ℂ) := by
    refine Polynomial.funext fun z => ?_
    rw [hA.eval_sectionPolynomial, hA.mapDifferential_cover v hv]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have h0 := Γ.degree_pos k
  rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
  congr 1
  by_cases hr : (Γ.degree k : ℕ) - 1 ≤ r
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hr
    rw [if_pos hr, hn, Nat.add_sub_cancel_left]
    rcases n with _ | _ | _ | n
    · rw [if_pos (by omega)]
      simp
    · rw [if_neg (by omega), if_pos (by omega)]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  · rw [if_neg hr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **The power series of the differential of `f`**: these are the sections whose terms of the
degrees less than that of a cover are zero, apart from the last one at a vertex that an automorphism
of the domain moves. -/
theorem sectionJets_eq_zero_iff (hd : 0 < d) {σ : lineSections f.curve.node f.toFun 2} :
    (∀ v (p : Fin (slots Γ ![] v).length), ∀ l < placeDegree Γ v p - freeOrder Γ v,
        hA.sectionJets v σ p l = 0) ↔
      σ ∈ LinearMap.range
        (mapDifferential f.mdifferentiable (branches_subset_specialSet f.curve)) := by
  have hfree {k s} (h : j k (endPoint s) ∈ f.curve.specialSet) :
      freeOrder Γ (slotVertex Γ ![] (.inl (k, s))) = 0 :=
    if_neg ((hA.cover_notMem_specialSet_iff (s := (k, s))).not.1 (not_not.2 h))
  have hfree' v : freeOrder Γ v ≤ 1 := by
    rw [freeOrder]
    split_ifs <;> simp
  obtain ⟨ζ, -, hr⟩ := hA.exists_torusField 0
  refine ⟨fun H => ?_, ?_⟩
  · have H' k s l (hl : l < Γ.degree k - freeOrder Γ (slotVertex Γ ![] (.inl (k, s)))) :
        (hA.sectionPolynomial 2 k σ).coeff (if s then 2 * Γ.degree k - l else l) = 0 := by
      obtain ⟨p, hp, h⟩ := exists_getElem?_slots (Γ := Γ) (m := ![]) (.inl (k, s))
      have h1 := H _ ⟨p, hp⟩ l (by rwa [placeDegree, h])
      rwa [hA.sectionJets_apply (p := ⟨p, hp⟩) (List.getElem?_eq_some_iff.1 h).2] at h1
    let q k r := (hA.sectionPolynomial 2 k σ).coeff r / (Γ.degree k : ℕ)
    obtain ⟨v, hv, hvk, -⟩ := exists_tensorMap_eq hr.mdifferentiable hr.isOpenEmbedding hr.disjoint
      (v := fun k => sphereField (q k (Γ.degree k - 1)) (q k (Γ.degree k)) (q k (Γ.degree k + 1)))
      (S := f.curve.specialSet) (fun _ => sphereField_mem) fun k p hp => by
        have h0 := Γ.degree_pos k
        rcases hr.preimage_subset k hp with rfl | rfl
        · refine (fieldValue_sphereField_zero ..).trans (div_eq_zero_iff.2 (.inl ?_))
          exact H' k false _ (by rw [hfree hp]; omega)
        · refine (fieldValue_sphereField_infty ..).trans
            (neg_eq_zero.2 (div_eq_zero_iff.2 (.inl ?_)))
          have h1 := H' k true (Γ.degree k - 1) (by rw [hfree hp]; omega)
          rwa [if_pos rfl, show 2 * (Γ.degree k : ℕ) - (Γ.degree k - 1) = Γ.degree k + 1 by omega]
            at h1
    have hσ k : hA.sectionPolynomial 2 k (mapDifferential f.mdifferentiable
        (branches_subset_specialSet f.curve) ⟨v, hv⟩) = hA.sectionPolynomial 2 k σ := by
      ext r
      have h0 : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
      have h1 := hfree' (slotVertex Γ ![] (.inl (k, false)))
      have h2 := hfree' (slotVertex Γ ![] (.inl (k, true)))
      rw [hA.coeff_mapDifferential ⟨v, hv⟩ (hvk k)]
      split_ifs with hr1 hr2 hr3
      · rw [← hr1, Nat.add_sub_cancel, hr1]
        exact div_mul_cancel₀ _ h0
      · exact (div_mul_cancel₀ _ h0).trans (congrArg _ hr2.symm)
      · exact (div_mul_cancel₀ _ h0).trans (congrArg _ hr3.symm)
      · rw [zero_mul, eq_comm]
        rcases lt_or_ge r (Γ.degree k) with h | h
        · exact H' k false r (by omega)
        · rcases le_or_gt r (2 * Γ.degree k) with h' | h'
          · have h3 := H' k true (2 * Γ.degree k - r) (by omega)
            rwa [if_pos rfl, Nat.sub_sub_self h'] at h3
          · exact hA.coeff_sectionPolynomial_eq_zero σ k (by omega)
    refine ⟨⟨v, hv⟩, sub_eq_zero.1 (hA.eq_zero_of_section (fun w => ?_) fun k => ?_)⟩
    · obtain ⟨k, s, hs, -, -⟩ := exists_slots_getElem_eq w ⟨0, length_slots_pos hd⟩
      rw [← hA.sectionJets_zero _ w ⟨0, length_slots_pos hd⟩, hA.sectionJets_apply hs, map_sub, hσ,
        sub_self, Polynomial.coeff_zero]
    · rw [map_sub, hσ, sub_self]
  · rintro ⟨v, rfl⟩ w p l hl
    obtain ⟨k, s, hs, rfl, hk⟩ := exists_slots_getElem_eq w p
    obtain ⟨α, β, γ, hv⟩ := exists_cover_field (hA.cover k).1 (hA.cover k).2.1 v.2.1
    rw [hA.sectionJets_apply hs, hA.coeff_mapDifferential v hv]
    refine mul_eq_zero_of_left ?_ _
    have h0 := Γ.degree_pos k
    rw [hk] at hl
    have key (h : l + 1 = Γ.degree k) : (if s then -γ else α) = 0 := by
      refine (hr.endValue_eq hv s).symm.trans (hr.endValue_eq_zero (s := (k, s)) ?_ v)
      by_contra hj
      have h1 := hA.cover_notMem_specialSet_iff.1 hj
      rw [freeOrder, if_pos h1] at hl
      omega
    cases s
    · simp only [Bool.false_eq_true, if_false] at key ⊢
      split_ifs with h1 h2 h3
      exacts [key h1, by omega, by omega, rfl]
    · simp only [if_true, neg_eq_zero] at key ⊢
      split_ifs with h1 h2 h3
      exacts [by omega, by omega, key (by omega), rfl]

end IsAssembly

/-- **Converging sections** have converging power series. -/
theorem tendsto_sectionJets {A : AssembledMap Γ ![]} {D : ℕ → AssembledMap Γ ![]}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    {x : ∀ k, lineSections (D k).map.curve.node (D k).map.toFun 2}
    {x₀ : lineSections A.map.curve.node A.map.toFun 2}
    (hx : ∀ b y, Tendsto (fun k => (x k).1 b (A.extend (D k) (fun v => h v k) y)) atTop
      (𝓝 (x₀.1 b y))) (v : Fin a ⊕ Fin b) :
    Tendsto (fun k => (D k).isAssembly.sectionJets v (x k)) atTop
      (𝓝 (A.isAssembly.sectionJets v x₀)) := by
  have hx' := (tendsto_section_iff (.inr two_pos) h x x₀).1 hx
  have h1 v := tendsto_pi_nhds.1 (((continuous_fst.tendsto _).comp hx')) v
  have h2 k r := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hx') k) r
  have key k r : Tendsto (fun n => ((D n).isAssembly.sectionPolynomial 2 k (x n)).coeff r) atTop
      (𝓝 ((A.isAssembly.sectionPolynomial 2 k x₀).coeff r)) := by
    rcases lt_trichotomy (r : ℤ) (2 * (Γ.degree k : ℕ)) with hr | hr | hr
    · obtain rfl | h0 := r.eq_zero_or_pos
      · simp only [IsAssembly.coeff_zero_sectionPolynomial]
        exact h1 _
      · exact h2 k ⟨r, Finset.mem_Ioo.2 ⟨by omega, hr⟩⟩
    · simp only [IsAssembly.coeff_last_sectionPolynomial _ _ k hr]
      exact h1 _
    · simp only [IsAssembly.coeff_sectionPolynomial_eq_zero _ _ k hr]
      exact tendsto_const_nhds
  refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun l => ?_
  obtain ⟨k, s, hs, -, -⟩ := exists_slots_getElem_eq v p
  simp only [IsAssembly.sectionJets_apply _ hs]
  exact key _ _

end GromovWitten.FixedMaps
