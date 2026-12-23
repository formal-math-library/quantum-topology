/-
Potentials of cocycles on paths modulo a subgroup.
-/
import Canon.Lemmas.FundamentalGroup.CocycleHom
import Canon.Lemmas.FundamentalGroup.CocyclePatch

/-!
# Potentials modulo a subgroup

A potential modulo a subgroup `N` of a cocycle on the paths inside a set is a function `φ` on the
set such that the value on every path from `a` to `b` lies in `(φ a)⁻¹ N (φ b)`.  It is a flat
section of the bundle of cosets of `N`.  If the cocycle is that of a fundamental group, then a
potential on the whole space exists exactly when the group is a conjugate of `N`; so potentials
modulo cyclic subgroups, which can be glued and pushed along homotopies, show that a fundamental
group is cyclic.

## Main definitions and results

* `VanKampen.IsPotentialMod Φ N U φ`: potentials modulo a subgroup.
* `VanKampen.IsPotentialMod.of_locally`: being a potential is a local property.
* `VanKampen.IsPotentialMod.push`, `exists_push`: a potential pulled back along a homotopy.
* `VanKampen.IsCocycleOn.exists_isPotentialMod_convex`: convex sets.
* `VanKampen.IsPotentialMod.exists_extension`: potentials extend over thin sets.
* `VanKampen.exists_forall_mem_zpowers`: a criterion for cyclic fundamental groups.
-/

open Set unitInterval Filter Topology Function

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]

/-- The points which a motion keeps inside the set `U`. -/
def keptIn (G : X → ℝ → X) (U : Set X) : Set X := {x | ∀ u ∈ Icc (0 : ℝ) 1, G x u ∈ U}

/-- The points which a motion keeps inside an open set form an open set. -/
theorem isOpen_keptIn {G : X → ℝ → X} {U : Set X} (hG : Continuous (uncurry G)) (hU : IsOpen U) :
    IsOpen (keptIn G U) :=
  isOpen_iff_mem_nhds.2 fun _ hx =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      hG.continuousAt.eventually (hU.mem_nhds (hx u hu))

/-- The function `φ` is a potential of `Φ` modulo the subgroup `N` inside the set `U`: the value
of `Φ` on every path inside `U` from `a` to `b` lies in `(φ a)⁻¹ N (φ b)`. -/
def IsPotentialMod (Φ : ∀ a b : X, Path a b → H) (N : Subgroup H) (U : Set X) (φ : X → H) :
    Prop :=
  ∀ ⦃a b : X⦄ (p : Path a b), (∀ t, p t ∈ U) → φ a * Φ a b p * (φ b)⁻¹ ∈ N

namespace IsPotentialMod

variable {Φ : ∀ a b : X, Path a b → H} {N : Subgroup H} {U V A W : Set X} {φ ψ : X → H}

/-- A potential inside a set is one inside every subset. -/
theorem mono (h : IsPotentialMod Φ N U φ) (hVU : V ⊆ U) : IsPotentialMod Φ N V φ :=
  fun _ _ p hp => h p fun t => hVU (hp t)

/-- A potential modulo a subgroup is one modulo every larger subgroup. -/
theorem mono_right {N' : Subgroup H} (h : IsPotentialMod Φ N U φ) (hN : N ≤ N') :
    IsPotentialMod Φ N' U φ :=
  fun _ _ p hp => hN (h p hp)

/-- A function that agrees with a potential modulo the subgroup is a potential. -/
theorem congr (h : IsPotentialMod Φ N U φ) (hψ : ∀ x ∈ U, ψ x * (φ x)⁻¹ ∈ N) :
    IsPotentialMod Φ N U ψ := by
  intro a b p hp
  have ha := hψ a (by simpa using hp 0)
  have hb := hψ b (by simpa using hp 1)
  have h1 := N.mul_mem (N.mul_mem ha (h p hp)) (N.inv_mem hb)
  have e : ψ a * (φ a)⁻¹ * (φ a * Φ a b p * (φ b)⁻¹) * (ψ b * (φ b)⁻¹)⁻¹ =
      ψ a * Φ a b p * (ψ b)⁻¹ := by group
  rwa [e] at h1

/-- Two potentials that agree at the end of a path modulo the subgroup agree at its beginning. -/
theorem agree (h : IsPotentialMod Φ N U φ) (h' : IsPotentialMod Φ N U ψ) {a b : X}
    (hab : JoinedIn U a b) (hb : ψ b * (φ b)⁻¹ ∈ N) : ψ a * (φ a)⁻¹ ∈ N := by
  have h1 := N.mul_mem (N.mul_mem (h' hab.somePath hab.somePath_mem) hb)
    (N.inv_mem (h hab.somePath hab.somePath_mem))
  have e : ψ a * Φ a b hab.somePath * (ψ b)⁻¹ * (ψ b * (φ b)⁻¹) *
      (φ a * Φ a b hab.somePath * (φ b)⁻¹)⁻¹ = ψ a * (φ a)⁻¹ := by group
  rwa [e] at h1

/-- The value on a segment of a curve. -/
theorem segOn_mem (h : IsPotentialMod Φ N U φ) {F : ℝ → X} {a b : ℝ}
    (hF : ContinuousOn F (uIcc a b)) (hU : MapsTo F (uIcc a b) U) :
    φ (F a) * segOn Φ F a b * (φ (F b))⁻¹ ∈ N := by
  rw [segOn_eq Φ hF]
  exact h _ fun t => hU (FundamentalGroup.add_mul_sub_mem_uIcc a b t)

/-- **Being a potential is a local property.** -/
theorem of_locally (hΦ : IsCocycleOn U Φ) (h : ∀ x ∈ U, ∃ O ∈ 𝓝 x, IsPotentialMod Φ N (O ∩ U) φ) :
    IsPotentialMod Φ N U φ := by
  intro a b p hp
  have hF : Continuous p.extend := p.continuous_extend
  have hFU : ∀ t, p.extend t ∈ U := fun t => hp _
  have hchasles : ∀ x y z, segOn Φ p.extend x y * segOn Φ p.extend y z = segOn Φ p.extend x z :=
    fun x y z => hΦ.segOn_mul_segOn ordConnected_univ hF.continuousOn (fun t _ => hFU t) trivial
      trivial trivial
  let s : ℝ → H := fun t => φ (p.extend 0) * segOn Φ p.extend 0 t * (φ (p.extend t))⁻¹
  have hs : IsLocallyConstant fun t => s t ∈ N := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨O, hO, hφ⟩ := h _ (hFU t)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds hO)
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    have hm := hφ.segOn_mem (F := p.extend) (a := t) (b := u) hF.continuousOn fun x hx =>
      ⟨hball ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu hx), hFU x⟩
    have e : s u = s t * (φ (p.extend t) * segOn Φ p.extend t u * (φ (p.extend u))⁻¹) := by
      simp only [s]
      rw [← hchasles 0 t u]
      group
    rw [e]
    exact propext (N.mul_mem_cancel_right hm)
  have h0 : s 0 ∈ N := by
    have e : s 0 = 1 := by simp only [s, hΦ.segOn_self (hFU 0), mul_one, mul_inv_cancel]
    rw [e]
    exact N.one_mem
  have h1 : s 1 ∈ N := (hs.apply_eq_of_preconnectedSpace 0 1).mp h0
  have e : s 1 = φ a * Φ a b p * (φ b)⁻¹ := by
    simp only [s, p.extend_zero, p.extend_one]
    rw [segOn_zero_one_eq Φ p fun t => (p.extend_apply t.2).symm]
  rwa [e] at h1

/-- **A potential pulled back along a homotopy.**  If the set `W` is moved inside `U` into a set
with a potential, then it has a potential: the value at the end of the motion, carried back. -/
theorem push (h : IsPotentialMod Φ N A φ) (hΦ : IsCocycleOn U Φ) {G : X → ℝ → X}
    (hG : ContinuousOn (uncurry G) (W ×ˢ Icc 0 1)) (hU : ∀ x ∈ W, ∀ u ∈ Icc (0 : ℝ) 1, G x u ∈ U)
    (h0 : ∀ x ∈ W, G x 0 = x) (h1 : ∀ x ∈ W, G x 1 ∈ A) :
    IsPotentialMod Φ N W fun x => φ (G x 1) * (segOn Φ (G x) 0 1)⁻¹ := by
  intro a b p hp
  have hK : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc 0 1).prod (convex_Icc 0 1)
  let g : ℝ × ℝ → X := fun z => G (p.extend z.1) z.2
  have hpW : ∀ t, p.extend t ∈ W := fun t => hp _
  have hg : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hG.comp (f := fun z : ℝ × ℝ => (p.extend z.1, z.2))
      ((p.continuous_extend.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun z hz => ⟨hpW z.1, hz.2⟩
  have hgU : MapsTo g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) U := fun z hz => hU _ (hpW z.1) _ hz.2
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the two ways round the square
  have e1 := hΦ.segOn_comp_mul_segOn_comp hK hg hgU (c₁ := fun t => (t, 0)) (c₂ := fun t => (1, t))
    (c₃ := fun t => (t, t)) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) (a₃ := 0) (b₃ := 1)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t ht => ⟨hI ▸ ht, h0I⟩)
    (fun t ht => ⟨h1I, hI ▸ ht⟩) (fun t ht => ⟨hI ▸ ht, hI ▸ ht⟩) rfl rfl rfl
  have e2 := hΦ.segOn_comp_mul_segOn_comp hK hg hgU (c₁ := fun t => (0, t)) (c₂ := fun t => (t, 1))
    (c₃ := fun t => (t, t)) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) (a₃ := 0) (b₃ := 1)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t ht => ⟨h0I, hI ▸ ht⟩)
    (fun t ht => ⟨hI ▸ ht, h1I⟩) (fun t ht => ⟨hI ▸ ht, hI ▸ ht⟩) rfl rfl rfl
  have ep : segOn Φ (fun t => g (t, 0)) 0 1 = Φ a b p :=
    segOn_zero_one_eq Φ p fun t => by
      show p t = G (p.extend t) 0
      rw [h0 _ (hpW t), p.extend_apply t.2]
  have ea : (fun t => g (0, t)) = G a := by
    funext t
    show G (p.extend 0) t = _
    rw [p.extend_zero]
  have eb : (fun t => g (1, t)) = G b := by
    funext t
    show G (p.extend 1) t = _
    rw [p.extend_one]
  have hm := h.segOn_mem (F := fun t => g (t, 1)) (a := 0) (b := 1)
    (hg.comp (by fun_prop) fun t ht => ⟨hI ▸ ht, h1I⟩) fun t _ => h1 _ (hpW t)
  have em : g (0, 1) = G a 1 ∧ g (1, 1) = G b 1 := ⟨congrFun ea 1, congrFun eb 1⟩
  rw [ep, eb] at e1
  rw [ea] at e2
  simp only [em.1, em.2] at hm
  have e : φ (G a 1) * (segOn Φ (G a) 0 1)⁻¹ * Φ a b p *
      (φ (G b 1) * (segOn Φ (G b) 0 1)⁻¹)⁻¹ =
      φ (G a 1) * segOn Φ (fun t => g (t, 1)) 0 1 * (φ (G b 1))⁻¹ := by
    have e3 := e2.trans e1.symm
    rw [mul_inv_rev, inv_inv]
    calc φ (G a 1) * (segOn Φ (G a) 0 1)⁻¹ * Φ a b p * (segOn Φ (G b) 0 1 * (φ (G b 1))⁻¹)
        = φ (G a 1) * ((segOn Φ (G a) 0 1)⁻¹ * (Φ a b p * segOn Φ (G b) 0 1)) *
          (φ (G b 1))⁻¹ := by group
      _ = _ := by rw [← e3, inv_mul_cancel_left]
  show φ (G a 1) * (segOn Φ (G a) 0 1)⁻¹ * Φ a b p *
      (φ (G b 1) * (segOn Φ (G b) 0 1)⁻¹)⁻¹ ∈ N
  rwa [e]

/-- **A potential moved along a homotopy.**  If the set `W` is moved inside `U` into a set with a
potential, then it has a potential, which agrees with the given one at every point that moves only
inside the set of the latter. -/
theorem exists_push (h : IsPotentialMod Φ N A φ) (hΦ : IsCocycleOn U Φ) {G : X → ℝ → X}
    (hG : ContinuousOn (uncurry G) (W ×ˢ Icc 0 1)) (hU : ∀ x ∈ W, ∀ u ∈ Icc (0 : ℝ) 1, G x u ∈ U)
    (h0 : ∀ x ∈ W, G x 0 = x) (h1 : ∀ x ∈ W, G x 1 ∈ A) :
    ∃ ψ, IsPotentialMod Φ N W ψ ∧
      ∀ x ∈ W, (∀ u ∈ Icc (0 : ℝ) 1, G x u ∈ A) → ψ x * (φ x)⁻¹ ∈ N := by
  refine ⟨_, h.push hΦ hG hU h0 h1, fun x hx hA => ?_⟩
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc : ContinuousOn (G x) (uIcc 0 1) := hI ▸
    hG.comp (f := fun u => (x, u)) (Continuous.prodMk_right x).continuousOn fun u hu => ⟨hx, hu⟩
  have h2 := N.inv_mem (h.segOn_mem hc fun u hu => hA u (hI ▸ hu))
  rwa [h0 x hx, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at h2

/-- A multiple of a potential modulo the trivial subgroup is one. -/
theorem const_mul (h : IsPotentialMod Φ ⊥ U φ) (c : H) :
    IsPotentialMod Φ ⊥ U fun x => c * φ x := by
  intro a b p hp
  have h1 := Subgroup.mem_bot.1 (h p hp)
  rw [Subgroup.mem_bot]
  calc c * φ a * Φ a b p * (c * φ b)⁻¹ = c * (φ a * Φ a b p * (φ b)⁻¹) * c⁻¹ := by group
    _ = 1 := by rw [h1, mul_one, mul_inv_cancel]

/-- The quotient of two potentials modulo the trivial subgroup is constant along paths. -/
theorem mul_inv_eq (h : IsPotentialMod Φ ⊥ U φ) (h' : IsPotentialMod Φ ⊥ U ψ) {a b : X}
    (hab : JoinedIn U a b) : ψ a * (φ a)⁻¹ = ψ b * (φ b)⁻¹ := by
  have h1 := (h.const_mul (ψ b * (φ b)⁻¹)).agree h' hab (by
    rw [inv_mul_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _)
  rw [Subgroup.mem_bot, mul_inv_rev, ← mul_assoc, mul_inv_eq_one] at h1
  exact h1

/-- A potential pulled back along a continuous map. -/
theorem comap {Y : Type*} [TopologicalSpace Y] {f : Y → X} (h : IsPotentialMod Φ N U φ)
    (hf : Continuous f) :
    IsPotentialMod (fun _ _ p => Φ _ _ (p.map hf)) N (f ⁻¹' U) fun y => φ (f y) :=
  fun _ _ p hp => h (p.map hf) hp

/-- **Transport along a section**: a potential of the cocycle which a continuous map pulls back
gives one of the cocycle, on every set on which the map has a continuous section. -/
theorem of_section {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) {V : Set Y}
    {ψ : Y → H} (h : IsPotentialMod (fun _ _ p => Φ _ _ (p.map hf)) N V ψ) {s : X → Y}
    (hs : ContinuousOn s U) (hV : MapsTo s U V) (hfs : ∀ x ∈ U, f (s x) = x) :
    IsPotentialMod Φ N U fun x => ψ (s x) := by
  intro a b p hp
  let q : Path (s a) (s b) :=
    ⟨⟨fun t => s (p t), hs.comp_continuous p.continuous hp⟩, by simp, by simp⟩
  have e : Φ _ _ (q.map hf) = Φ a b p := congr_of_forall_eq Φ _ p fun t => hfs _ (hp t)
  exact e ▸ h q fun t => hV (hp t)

/-- **Transport along a homeomorphism**: a potential of the cocycle which a homeomorphism pulls
back gives one of the cocycle. -/
theorem of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ X) {ψ : Y → H}
    (h : IsPotentialMod (fun _ _ p => Φ _ _ (p.map e.continuous)) N (e ⁻¹' U) ψ) :
    IsPotentialMod Φ N U fun x => ψ (e.symm x) :=
  h.of_section e.continuous e.symm.continuous.continuousOn (fun x hx => by simpa using hx)
    fun x _ => e.apply_symm_apply x

/-- **Gluing along a connected overlap**: a potential and one modulo the trivial subgroup, on sets
that cover a set locally and whose common points are joined to one of them, give a potential. -/
theorem exists_union (h : IsPotentialMod Φ N W φ) (h' : IsPotentialMod Φ ⊥ V ψ)
    (hΦ : IsCocycleOn U Φ) (hU : ∀ x ∈ U, V ∈ 𝓝[U] x ∨ W ∈ 𝓝[U] x) {b : X}
    (hb : ∀ a ∈ V ∩ W, JoinedIn (V ∩ W) a b) : ∃ χ, IsPotentialMod Φ N U χ := by
  classical
  have hc := h'.const_mul (φ b * (ψ b)⁻¹)
  refine ⟨fun x => if x ∈ W then φ x else φ b * (ψ b)⁻¹ * ψ x, .of_locally hΦ fun x hx => ?_⟩
  rcases hU x hx with h1 | h1
  · obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine ⟨O, hO, ((hc.mono hOV).mono_right bot_le).congr fun y hy => ?_⟩
    by_cases hyW : y ∈ W
    · rw [if_pos hyW]
      refine ((hc.mono inter_subset_left).mono_right bot_le).agree (h.mono inter_subset_right)
        (hb y ⟨hOV hy, hyW⟩) ?_
      rw [inv_mul_cancel_right, mul_inv_cancel]
      exact N.one_mem
    · rw [if_neg hyW, mul_inv_cancel]
      exact N.one_mem
  · obtain ⟨O, hO, hOW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine ⟨O, hO, (h.mono hOW).congr fun y hy => ?_⟩
    rw [if_pos (hOW hy), mul_inv_cancel]
    exact N.one_mem

end IsPotentialMod

/-- On a convex set a cocycle has a potential. -/
theorem IsCocycleOn.exists_isPotentialMod_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U K : Set E} {Φ : ∀ a b : E, Path a b → H} (hΦ : IsCocycleOn U Φ)
    (hK : Convex ℝ K) (hKU : K ⊆ U) : ∃ φ, IsPotentialMod Φ ⊥ K φ := by
  obtain ⟨u, hu⟩ := (hΦ.mono hKU).exists_potential_of_loops fun {a} p hp => by
    have ha : a ∈ K := by simpa using hp 0
    have := hK.contractibleSpace ⟨a, ha⟩
    let ι : C(K, E) := ⟨Subtype.val, continuous_subtype_val⟩
    have e := hΦ.map_eq ι (fun z => hKU z.2) (p.subtypeMk hp) (Path.refl (⟨a, ha⟩ : K))
    refine (congr_of_forall_eq Φ p _ fun t => rfl).trans (e.trans ?_)
    exact hΦ.of_forall_eq_const (hKU ha) _ fun t => rfl
  refine ⟨u, fun a b p hp => ?_⟩
  rw [hu p hp, Subgroup.mem_bot]
  group

/-- **Extension over a thin set.**  Let a potential be given on a dense part of an open set, and let
every point of the open set have a small convex neighbourhood in which any two points of the part
are joined.  Then the potential extends. -/
theorem IsPotentialMod.exists_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U D : Set E} {Φ : ∀ a b : E, Path a b → H} {N : Subgroup H} {φ : E → H}
    (h : IsPotentialMod Φ N D φ) (hΦ : IsCocycleOn U Φ)
    (hloc : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ Convex ℝ O ∧ O ⊆ U ∧
      ∀ a ∈ O ∩ D, ∀ b ∈ O ∩ D, JoinedIn (O ∩ D) a b)
    (hD : ∀ x ∈ U, ∀ O, IsOpen O → x ∈ O → (O ∩ D).Nonempty) :
    ∃ ψ, IsPotentialMod Φ N U ψ := by
  choose! O hO hxO hconv hOU hj using hloc
  choose! r hr using fun x hx => hD x hx (O x) (hO x hx) (hxO x hx)
  choose! χ hχ using fun x hx => hΦ.exists_isPotentialMod_convex (hconv x hx) (hOU x hx)
  -- the potential on the neighbourhood of a point
  let κ : E → E → H := fun x y => φ (r x) * (χ x (r x))⁻¹ * χ x y
  have hκ : ∀ x ∈ U, IsPotentialMod Φ N (O x) (κ x) := fun x hx =>
    ((hχ x hx).const_mul _).mono_right bot_le
  have hag : ∀ x ∈ U, ∀ y ∈ O x ∩ D, φ y * (κ x y)⁻¹ ∈ N := fun x hx y hy =>
    ((hκ x hx).mono inter_subset_left).agree (h.mono inter_subset_right)
      (hj x hx y hy (r x) (hr x hx)) (by
        simp only [κ]
        rw [inv_mul_cancel_right, mul_inv_cancel]
        exact N.one_mem)
  refine ⟨fun x => κ x x, .of_locally hΦ fun x hx => ⟨O x, (hO x hx).mem_nhds (hxO x hx),
    ((hκ x hx).mono inter_subset_left).congr fun y hy => ?_⟩⟩
  obtain ⟨w, ⟨hwy, hwx⟩, hwD⟩ := hD y hy.2 (O y ∩ O x) ((hO y hy.2).inter (hO x hx))
    ⟨hxO y hy.2, hy.1⟩
  have hw := N.mul_mem (N.inv_mem (hag y hy.2 w ⟨hwy, hwD⟩)) (hag x hx w ⟨hwx, hwD⟩)
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hw
  refine ((hκ x hx).mono inter_subset_right).agree ((hκ y hy.2).mono inter_subset_left) ?_ hw
  exact JoinedIn.of_segment_subset
    (((hconv y hy.2).inter (hconv x hx)).segment_subset ⟨hxO y hy.2, hy.1⟩ ⟨hwy, hwx⟩)

/-- **A criterion for cyclic fundamental groups.**  If every cocycle on the paths inside `U` has a
potential modulo a cyclic subgroup, then the fundamental groups of `U` are cyclic. -/
theorem exists_forall_mem_zpowers {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsPathConnected U)
    (h : ∀ {H : Type} [Group H] (Φ : ∀ a b : X, Path a b → H), IsCocycleOn U Φ →
      ∃ (m : H) (φ : X → H), IsPotentialMod Φ (Subgroup.zpowers m) U φ) (x : U) :
    ∃ m : FundamentalGroup U x, ∀ g, g ∈ Subgroup.zpowers m := by
  obtain ⟨Φ, hΦ, hl⟩ := exists_isCocycleOn_of_hom hU x.2 (MonoidHom.id (FundamentalGroup U x))
  obtain ⟨m, φ, hφ⟩ := h Φ hΦ
  refine ⟨(φ x)⁻¹ * m * φ x, fun g => ?_⟩
  induction g using Quotient.inductionOn with | _ l =>
  have h1 := hφ (l.map continuous_subtype_val) fun t => (l t).2
  rw [hl _ fun t => (l t).2] at h1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h1
  refine Subgroup.mem_zpowers_iff.2 ⟨-n, ?_⟩
  have e : (φ x)⁻¹ * m * φ x = (φ x)⁻¹ * m * ((φ x)⁻¹)⁻¹ := by rw [inv_inv]
  rw [e, conj_zpow, zpow_neg, hn]
  simp only [MonoidHom.id_apply, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [inv_mul_cancel, mul_one]
  rfl

end VanKampen
