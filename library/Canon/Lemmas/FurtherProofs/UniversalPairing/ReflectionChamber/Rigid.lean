/-
The planes of the generators bound a chamber when automorphisms are induced by isometries.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Colouring
import Canon.Lemmas.GroupTheory.CoxeterExtension.GenInjective
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Conjugates
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Group

/-!
# The chamber of the generators

Let an extension of a right-angled Coxeter group act discretely and faithfully on hyperbolic
3-space, the generators by reflections.  Every generator is conjugate to exactly one simple
reflection of the chamber of a point, adjacent generators to orthogonal ones.  With the action of
the acting group on the chamber this gives an automorphism of the extension.  If an isometry
induces it, as it does by Mostow's theorem for a lattice, then the isometry carries the planes of
the generators themselves to the simple planes, so they bound a chamber that the acting group
keeps.

## Main results

* `UniversalPairing.isReflectionRep_of_colour`: a colouring makes reflections commute.
* `UniversalPairing.IsReflectionRep.exists_walls`: the planes of the generators.
* `UniversalPairing.IsReflectionRep.finite_near`: they are locally finite.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Hyperbolic Set

noncomputable section

namespace UniversalPairing

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} {hD : IsInvariant G D}
  {ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- With an invariant colouring by finitely many colours, adjacent vertices coloured differently,
reflections whose product has finite order commute. -/
theorem isReflectionRep_of_colour {K : Type*} [Finite K] (c : F → K)
    (hc : ∀ (g : G) (x : F), c (g • x) = c x) (hne : ∀ x y, D.Adj x y → c x ≠ c y)
    (htf : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) (hinj : Function.Injective ρ)
    (hfin : ∀ p r, {z | dist (ρ z p) p ≤ r}.Finite)
    (hrefl : ∀ x, ∃ u : Wall, u.refl = ρ (gen hD x)) : IsReflectionRep ρ where
  injective := hinj
  finite_dist := hfin
  exists_refl := hrefl
  commute z z' h := by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hk : (z.1 * z'.1) ^ 2 ∈ (colourHom hD c hc).ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact funext fun k => Int.units_sq _
    have := eq_one_of_pow_eq_one_of_colour hD c hc hne htf hk hn.ne'
      (by rw [← pow_mul, mul_comm, pow_mul, h1, one_pow])
    have hz := inv_eq_of_mul_eq_one_right z.mul_self
    have hz' := inv_eq_of_mul_eq_one_right z'.mul_self
    rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, hz, hz'] at this
    exact this

/-- A conjugate of a generator in the Coxeter group. -/
theorem conj_ofGen {x : F} {e : Ext hD} (he : e.right = 1) :
    ((Reflection.ofGen hD x).conj e).1 = SemidirectProduct.inl
      (e.left * D.coxeterMatrix.toCoxeterSystem.simple x * e.left⁻¹) := by
  have h : e = SemidirectProduct.inl e.left := SemidirectProduct.ext rfl he
  rw [map_mul, map_mul, map_inv, ← h]
  rfl

/-- Generators conjugate in the Coxeter group are equal. -/
theorem eq_of_conj_ofGen {x y : F} {e e' : Ext hD} (he : e.right = 1) (he' : e'.right = 1)
    (h : (Reflection.ofGen hD x).conj e = (Reflection.ofGen hD y).conj e') : x = y := by
  have h' := congrArg Subtype.val h
  rw [conj_ofGen he, conj_ofGen he', SemidirectProduct.inl_inj] at h'
  refine eq_of_conj_simple (a := e'.left⁻¹ * e.left) ?_
  calc _ = e'.left⁻¹ * (e.left * D.coxeterMatrix.toCoxeterSystem.simple x * e.left⁻¹) *
        e'.left := by group
    _ = _ := by rw [h']; group

namespace IsFamilyOf

variable {P : ReflectionFamily (Reflection hD)} (hP : IsFamilyOf P ρ)

/-- The graph of the simple reflections, adjacent when their planes are orthogonal. -/
def simpleGraph (P : ReflectionFamily (Reflection hD)) : SimpleGraph {z // P.IsSimple z} where
  Adj z z' := z ≠ z' ∧ (P.wall z).inner (P.wall z') = 0
  symm := ⟨fun z z' hz => ⟨hz.1.symm, by rw [Wall.inner_comm, hz.2]⟩⟩
  loopless := ⟨fun _ hz => hz.1 rfl⟩

/-- Adjacent simple reflections commute. -/
theorem commute_refl (z z' : {z // P.IsSimple z}) (h : (simpleGraph P).Adj z z') :
    Commute (P.wall z.1).refl (P.wall z'.1).refl :=
  (commute_iff_eq _ _).2 (Wall.refl_comm h.2)

/-- The Coxeter group of the simple reflections acts. -/
def simpleHom (P : ReflectionFamily (Reflection hD)) :
    (simpleGraph P).coxeterMatrix.Group →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (simpleGraph P).coxeterLift (fun z => (P.wall z.1).refl) (fun _ => Wall.refl_mul_refl _)
    commute_refl

/-- A generator acts as its reflection. -/
theorem simpleHom_simple (z : {z // P.IsSimple z}) :
    simpleHom P ((simpleGraph P).coxeterMatrix.toCoxeterSystem.simple z) = (P.wall z.1).refl :=
  SimpleGraph.coxeterLift_simple _ _ _ _ z

/-- The planes of a right-angled family move each other as in the chamber lemma. -/
theorem pair_of_inner {u v : Wall} {o : UpperHalfSpace} (hu : 0 < u.value o) (hv : 0 < v.value o)
    (h : u.inner v ≤ -1) :
    (∀ p ∈ {p | 0 < v.value p}, v.refl • p ∈ {p | 0 < u.value p}) ∧
      ∀ p ∈ {p | 0 < u.value p}, u.refl • p ∈ {p | 0 < v.value p} := by
  constructor <;> intro p hp
  · have h1 := Wall.value_add_pos p h (add_pos hu hv)
    have hp' : 0 < v.value p := hp
    show 0 < u.value (v.refl p)
    rw [Wall.value_refl, Wall.inner_comm]
    nlinarith
  · have h1 := Wall.value_add_pos p h (add_pos hu hv)
    have hp' : 0 < u.value p := hp
    show 0 < v.value (u.refl p)
    rw [Wall.value_refl]
    nlinarith

/-- Reflections in orthogonal planes keep each other's sides. -/
theorem mem_of_inner {u v : Wall} (h : u.inner v = 0) :
    ∀ p ∈ {p | 0 < u.value p}, v.refl • p ∈ {p | 0 < u.value p} := fun p hp => by
  have hp' : 0 < u.value p := hp
  show 0 < u.value (v.refl p)
  rw [Wall.value_refl, Wall.inner_comm, h]
  simpa using hp'

/-- The Coxeter group of the simple reflections acts faithfully. -/
theorem simpleHom_injective : Function.Injective (simpleHom P) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  refine coxeter_eq_one_of_smul_mem (f := fun z : {z // P.IsSimple z} => (P.wall z.1).refl)
    (A := fun z => {p | 0 < (P.wall z.1).value p}) (p := P.base)
    (fun _ => Wall.refl_mul_refl _) commute_refl (fun z z' hne => ?_)
    (fun z p hp hp' => ?_) (fun z => P.value_base_pos z) ?_
  · rcases P.inner_eq_zero_or_le z.2 z'.2 fun e => hne (Subtype.ext e) with h | h
    · exact Or.inl ⟨⟨hne, h⟩, mem_of_inner h⟩
    · exact Or.inr (pair_of_inner (P.value_base_pos z) (P.value_base_pos z') h)
  · have h1 : 0 < (P.wall z.1).value p := hp
    have h2 : 0 < (P.wall z.1).value ((P.wall z.1).refl p) := hp'
    rw [Wall.value_refl_self] at h2
    linarith
  · change simpleHom P w • P.base ∈ _
    rw [hw, one_smul]
    exact fun z => P.value_base_pos z

include hP

/-- The action of an element of the Coxeter group comes from the simple reflections. -/
theorem exists_simpleHom_eq {e : Ext hD} (he : e.right = 1) : ∃ w, simpleHom P w = ρ e := by
  have hle : P.simpleWalls.group ≤ (simpleHom P).range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨_, simpleHom_simple z⟩
  exact hle (hP.map_mem_group he)

/-- Simple reflections that are conjugate in the Coxeter group are equal. -/
theorem eq_of_conj {e : Ext hD} (he : e.right = 1) {z z' : Reflection hD} (hz : P.IsSimple z)
    (hz' : P.IsSimple z') (h : z' = z.conj e) : z = z' := by
  subst h
  obtain ⟨w, hw⟩ := hP.exists_simpleHom_eq he
  have key : w * (simpleGraph P).coxeterMatrix.toCoxeterSystem.simple ⟨z, hz⟩ * w⁻¹ =
      (simpleGraph P).coxeterMatrix.toCoxeterSystem.simple ⟨z.conj e, hz'⟩ := by
    refine simpleHom_injective ?_
    rw [map_mul, map_mul, map_inv, hw, simpleHom_simple, simpleHom_simple, hP, hP, ← map_inv,
      ← map_mul, ← map_mul]
    rfl
  exact congrArg Subtype.val (eq_of_conj_simple key)

/-- Every generator is conjugate, in the Coxeter group, to a simple reflection. -/
theorem exists_simple (hρ : Function.Injective ρ) (x : F) :
    ∃ z, P.IsSimple z ∧ ∃ e : Ext hD, e.right = 1 ∧ z = (Reflection.ofGen hD x).conj e := by
  obtain ⟨g, hg, z, hz, h⟩ := P.exists_conj_simple (Reflection.ofGen hD x)
  obtain ⟨e, he, rfl⟩ := hP.exists_of_mem_group hg
  refine ⟨z, hz, e, he, Subtype.ext (hρ ?_)⟩
  rw [← hP, ← h, hP, ← map_inv, ← map_mul, ← map_mul]
  rfl

/-- Simple reflections conjugate to adjacent generators have orthogonal planes. -/
theorem inner_eq_zero {x y : F} (hxy : D.Adj x y) {e e' : Ext hD} (he : e.right = 1)
    (he' : e'.right = 1) (hz : P.IsSimple ((Reflection.ofGen hD x).conj e))
    (hz' : P.IsSimple ((Reflection.ofGen hD y).conj e')) :
    (P.wall ((Reflection.ofGen hD x).conj e)).inner
      (P.wall ((Reflection.ofGen hD y).conj e')) = 0 := by
  by_contra h0
  obtain ⟨w, hw⟩ := hP.exists_simpleHom_eq (e := e⁻¹) (by simp [he])
  obtain ⟨w', hw'⟩ := hP.exists_simpleHom_eq (e := e'⁻¹) (by simp [he'])
  have key : ∀ {x : F} {e : Ext hD} {w} (hz : P.IsSimple ((Reflection.ofGen hD x).conj e)),
      simpleHom P w = ρ e⁻¹ → simpleHom P (w * (simpleGraph P).coxeterMatrix.toCoxeterSystem.simple
        ⟨(Reflection.ofGen hD x).conj e, hz⟩ * w⁻¹) = ρ (gen hD x) := fun {x e w} hz hw => by
    rw [map_mul, map_mul, map_inv, hw, simpleHom_simple, hP, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg ρ ?_
    change e⁻¹ * (e * gen hD x * e⁻¹) * e⁻¹⁻¹ = gen hD x
    group
  refine not_commute_conj_simple (D := simpleGraph P) (x := ⟨_, hz⟩) (y := ⟨_, hz'⟩)
    (fun h => ?_) (fun h => h0 h.2) w w' ?_
  · have h' := congrArg Subtype.val h
    exact hxy.ne (eq_of_conj_ofGen he he' h')
  · refine Commute.of_map simpleHom_injective ?_
    rw [key hz hw, key hz' hw']
    exact (commute_gen hD hxy).map ρ

/-- Simple reflections conjugate to generators that are not adjacent have planes apart. -/
theorem inner_le {x y : F} (hρ : Function.Injective ρ) (hne : x ≠ y) (hxy : ¬ D.Adj x y)
    {e e' : Ext hD} (he : e.right = 1) (he' : e'.right = 1)
    (hz : P.IsSimple ((Reflection.ofGen hD x).conj e))
    (hz' : P.IsSimple ((Reflection.ofGen hD y).conj e')) :
    (P.wall ((Reflection.ofGen hD x).conj e)).inner
      (P.wall ((Reflection.ofGen hD y).conj e')) ≤ -1 := by
  refine (P.inner_eq_zero_or_le hz hz' fun h => hne (eq_of_conj_ofGen he he' h)).resolve_left
    fun h0 => not_commute_conj_simple hne hxy e.left e'.left ?_
  have hcomm : Commute (ρ ((Reflection.ofGen hD x).conj e).1)
      (ρ ((Reflection.ofGen hD y).conj e').1) := by
    rw [← hP, ← hP]
    exact (commute_iff_eq _ _).2 (Wall.refl_comm h0)
  have := Commute.of_map hρ hcomm
  rw [conj_ofGen he, conj_ofGen he'] at this
  exact Commute.of_map SemidirectProduct.inl_injective this

end IsFamilyOf

/-- Only finitely many planes of generators come near a point. -/
theorem IsReflectionRep.finite_near (h : IsReflectionRep ρ) {wall : F → Wall}
    (hw : ∀ x, (wall x).refl = ρ (gen hD x)) (p : UpperHalfSpace) (R : ℝ) :
    {x | |(wall x).value p| ≤ R}.Finite := by
  refine Wall.finite_near_of_finite_dist wall (Γ := ρ.range)
    (fun x y e => gen_injective hD (h.injective (by simpa only [hw] using e)))
    (fun x => ⟨_, (hw x).symm⟩) (fun q r => ?_) p R
  refine ((h.finite_dist q r).image ρ).subset ?_
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  exact ⟨z, hz, rfl⟩

/-- **The planes of the generators.** If every automorphism of the extension is induced by an
isometry, the planes of the generators can be oriented so that adjacent ones are orthogonal and
the others apart, towards a common point, and so that the acting group keeps the orientation. -/
theorem IsReflectionRep.exists_walls (h : IsReflectionRep ρ)
    (hrigid : ∀ α : Ext hD ≃* Ext hD, ∃ T : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ z, ρ (α z) = T * ρ z * T⁻¹) :
    ∃ (wall : F → Wall) (o : UpperHalfSpace), (∀ x, (wall x).refl = ρ (gen hD x)) ∧
      (∀ g x p, (wall (g • x)).value (ρ (incl hD g) p) = (wall x).value p) ∧
      (∀ x y, D.Adj x y → (wall x).inner (wall y) = 0) ∧
      (∀ x y, x ≠ y → ¬ D.Adj x y → (wall x).inner (wall y) ≤ -1) ∧
      ∀ x, 0 < (wall x).value o := by
  obtain ⟨P, hP⟩ := h.exists_family
  -- the simple reflection of a generator
  have hex : ∀ x, ∃ e : Ext hD, e.right = 1 ∧ P.IsSimple ((Reflection.ofGen hD x).conj e) :=
    fun x => by
      obtain ⟨z, hz, e, he, rfl⟩ := hP.exists_simple h.injective x
      exact ⟨e, he, hz⟩
  choose e he hs using hex
  set r : F → Reflection hD := fun x => (Reflection.ofGen hD x).conj (e x) with hr
  have huniq : ∀ {z : Reflection hD} {x} {f : Ext hD}, f.right = 1 → P.IsSimple z →
      z = (Reflection.ofGen hD x).conj f → z = r x := fun {z x f} hf hz hzf => by
    refine hP.eq_of_conj (e := e x * f⁻¹) (by simp [he, hf]) hz (hs x) (Subtype.ext ?_)
    rw [hzf]
    change e x * gen hD x * (e x)⁻¹ = e x * f⁻¹ * (f * gen hD x * f⁻¹) * (e x * f⁻¹)⁻¹
    group
  -- the acting group on the chamber
  choose a ha har using hP.exists_mem_chamberGroup h.finite_dist
  let A : G →* Ext hD := MonoidHom.mk' a fun g g' => hP.eq_of_right_eq h.injective (ha _)
    (hP.chamberGroup.mul_mem (ha g) (ha g')) (by simp [har])
  have hA : ∀ g x, A g * (r x).1 * (A g)⁻¹ = (r (g • x)).1 := fun g x => by
    refine congrArg Subtype.val (huniq (z := (r x).conj (a g)) (f := a g * e x * (incl hD g)⁻¹)
      (by simp [har, he]) (hP.isSimple_conj (ha g) (hs x)) (Subtype.ext ?_))
    change a g * (e x * gen hD x * (e x)⁻¹) * (a g)⁻¹ = a g * e x * (incl hD g)⁻¹ *
      gen hD (g • x) * (a g * e x * (incl hD g)⁻¹)⁻¹
    rw [← incl_mul_gen_mul_inv]
    group
  have hcomm : ∀ x y, D.Adj x y → Commute (r x).1 (r y).1 := fun x y hxy => by
    refine Commute.of_map h.injective ?_
    rw [← hP, ← hP]
    exact (commute_iff_eq _ _).2 (Wall.refl_comm (hP.inner_eq_zero hxy (he x) (he y) (hs x) (hs y)))
  let α : Ext hD →* Ext hD := lift hD A (fun x => (r x).1) (fun x => (r x).mul_self) hcomm hA
  have hαgen : ∀ x, α (gen hD x) = (r x).1 := fun x => lift_gen hD _ _ _ _ _ x
  have hαincl : ∀ g, α (incl hD g) = A g := fun g => lift_incl hD _ _ _ _ _ g
  have hval : ∀ g x p, (P.wall (r (g • x))).value (ρ (A g) p) = (P.wall (r x)).value p :=
    fun g x p => by
      rw [show r (g • x) = (r x).conj (a g) from Subtype.ext (hA g x).symm]
      exact hP.value_conj (ha g) _ p
  -- it is an automorphism
  have hinj : Function.Injective α := by
    have hrρ : ∀ x, (P.wall (r x)).refl = ρ (r x).1 := fun x => hP (r x)
    have key := lift_injective_of_chamber (X := UpperHalfSpace)
      (f := fun x => (P.wall (r x)).refl) (A := fun x => {p | 0 < (P.wall (r x)).value p})
      (fun x => Wall.refl_mul_refl _)
      (fun x y hxy => by rw [hrρ, hrρ]; exact (hcomm x y hxy).map ρ)
      hD (ρ.comp A) (fun g x => by rw [hrρ, hrρ, ← hA, map_mul, map_mul, map_inv]; rfl)
      (fun x y hne => ?_) (fun x p hp hp' => ?_) (fun g p hp x => ?_)
      (h.injective.comp fun g g' hg => by simpa [A, har] using congrArg SemidirectProduct.right hg)
      ⟨P.base, fun x => P.value_base_pos _⟩
    · refine Function.Injective.of_comp (f := ρ) ?_
      convert key using 1
      refine congrArg DFunLike.coe (hom_ext hD (φ₁ := ρ.comp α) (fun x => ?_) fun g => ?_)
      · rw [lift_gen, hrρ, ← hαgen]
        rfl
      · rw [lift_incl, MonoidHom.comp_apply, MonoidHom.comp_apply, hαincl]
    · by_cases hxy : D.Adj x y
      · exact Or.inl ⟨hxy, IsFamilyOf.mem_of_inner
          (hP.inner_eq_zero hxy (he x) (he y) (hs x) (hs y))⟩
      · exact Or.inr (IsFamilyOf.pair_of_inner (P.value_base_pos _) (P.value_base_pos _)
          (hP.inner_le h.injective hne hxy (he x) (he y) (hs x) (hs y)))
    · have h1 : 0 < (P.wall (r x)).value p := hp
      have h2 : 0 < (P.wall (r x)).value ((P.wall (r x)).refl p) := hp'
      rw [Wall.value_refl_self] at h2
      linarith
    · show 0 < (P.wall (r x)).value (ρ (A g) p)
      rw [← smul_inv_smul g x, hval]
      exact hp _
  have hsurj : Function.Surjective α := fun z => by
    have hle : P.simpleWalls.group ≤ α.range.map ρ := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨f, x, hf, hz⟩ := z.1.exists_eq_conj
      refine ⟨(r x).1, ⟨gen hD x, hαgen x⟩, ?_⟩
      rw [← huniq hf z.2 hz]
      exact (hP z.1).symm
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hle (hP.map_mem_group (e := z * (A z.right)⁻¹) (by simp [A, har]))
    refine ⟨w * incl hD z.right, ?_⟩
    rw [map_mul, h.injective hw, hαincl, inv_mul_cancel_right]
  obtain ⟨T, hT⟩ := hrigid (MulEquiv.ofBijective α ⟨hinj, hsurj⟩)
  have hT' : ∀ z, ρ (α z) = T * ρ z * T⁻¹ := hT
  choose wall hwall using fun x => Wall.exists_value_apply_eq T⁻¹ (P.wall (r x))
  have hwall' : ∀ x p, (wall x).value p = (P.wall (r x)).value (T p) := fun x p => by
    rw [← hwall, IsometryEquiv.inv_apply_self]
  refine ⟨wall, T⁻¹ P.base, fun x => ?_, fun g x p => ?_, fun x y hxy => ?_, fun x y hne hxy => ?_,
    fun x => ?_⟩
  · rw [← Wall.conj_refl (hwall x), hP, ← hαgen, hT']
    group
  · rw [hwall', hwall', ← hval g x, ← hαincl, hT']
    simp
  · rw [Wall.inner_eq_of_value_apply_eq (hwall x) (hwall y)]
    exact hP.inner_eq_zero hxy (he x) (he y) (hs x) (hs y)
  · rw [Wall.inner_eq_of_value_apply_eq (hwall x) (hwall y)]
    exact hP.inner_le h.injective hne hxy (he x) (he y) (hs x) (hs y)
  · rw [hwall]
    exact P.value_base_pos _

end UniversalPairing

end
