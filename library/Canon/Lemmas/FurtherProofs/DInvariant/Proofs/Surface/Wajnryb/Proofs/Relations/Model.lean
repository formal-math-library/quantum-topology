import Canon.Bridge.Proofs.Surface.StandardModel
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Formulas
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.FreeHomotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists
import Canon.Surface.Wajnryb.Proofs.Relations.ChainAction
import Canon.Surface.Wajnryb.Proofs.Relations.ModelChain

/-!
# The twists of the configuration on the standard surface

The twist round consecutive holes, the twist over a gap and the twist along a rim are left-handed
Dehn twists, and they induce on the loops of the standard surface the automorphisms of a chain
action.

## Main definitions

* `FurtherProofs.DInvariant.Canon.StandardSurface.closedOriented`: the standard surface with the
  orientation of its collar.
* `FurtherProofs.DInvariant.Canon.StandardSurface.loopAut`: a diffeomorphism fixing the base point
  on the loops.

## Main results

* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.of_isotopic`: a twist about a curve is one
  about every isotopic curve.
* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_roundTwist`,
  `FurtherProofs.DInvariant.Canon.StandardSurface.exists_ovalTwist`
* `FurtherProofs.DInvariant.Canon.StandardSurface.exists_chainTwists`: the twists of the
  configuration act as a chain. -/

noncomputable section

open Set Function

open scoped Manifold ContDiff unitInterval

open Canon.CharacterVariety.HandlebodyDensity

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

/-- A twist about a curve is one about every isotopic curve. -/
theorem IsLeftDehnTwist.of_isotopic {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {c c' : Set S} {φ : HomeoMod o (∅ : Set S)}
    (h : IsLeftDehnTwist o c φ) (hcc' : IsotopicWithCompactSupport c c') :
    IsLeftDehnTwist o c' φ := by
  obtain ⟨G, hG, hG0, -, hG1⟩ := hcc'
  set γ : homeoGroup o (∅ : Set S) :=
    ⟨G 1, mem_homeoGroup_empty (Manifold.Orientation.homeomorphPreserves_of_family hG hG0)⟩
  have hγ : (QuotientGroup.mk γ : HomeoMod o (∅ : Set S)) = 1 :=
    (HomeoMod.mk_eq_mk_of_family (f := (1 : homeoGroup o (∅ : Set S))) (f' := γ) hG hG0
      fun z => rfl).symm
  have h' := h.conj γ
  rw [hγ, one_mul, inv_one, mul_one] at h'
  exact hG1 ▸ h'

end FurtherProofs.DInvariant.Surface

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon.StandardSurface

open FurtherProofs.DInvariant

open Canon.HandlebodyProfile Canon.RegularFunction

open Canon.Skein.Torus (planeManifoldOrientation)

variable {g i j k : ℕ}

variable (g) in
/-- The standard surface with the orientation of its collar. -/
def closedOriented : _root_.Surface.ClosedOriented (Surface g) g where
  orientation := leftOrientation g
  isOfType := _root_.Surface.isOfType_of_homeomorph_standard
    (_root_.Surface.nonempty_homeomorph_closedModel_standard g).some

variable (g) in
/-- The loops of the standard surface. -/
@[reducible] def LoopGroup : Type := FundamentalGroup (Surface g) (base g)

/-- The map of loops at a fixed point as a change of base point after the map. -/
theorem mapOfEq_eq {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x : X} (h : f x = x)
    (u : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f h u = FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl x).cast h rfl) (FundamentalGroup.map f x u) := by
  have key : ∀ (y : X) (h : f x = y), FundamentalGroup.mapOfEq f h u =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl y).cast h rfl)
        (FundamentalGroup.map f x u) := by
    rintro _ rfl
    simp [FundamentalGroup.mapOfEq, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  exact key x h

/-- The action of a diffeomorphism fixing the base point is bijective. -/
theorem bijective_loopAction (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g) :
    Bijective (loopAction φ hb) := by
  have h : ⇑(loopAction φ hb) = ⇑(FundamentalGroup.fundamentalGroupMulEquivOfPath
      ((Path.refl (base g)).cast hb rfl)) ∘
      FundamentalGroup.map (φ.toHomeomorph : C(Surface g, Surface g)) (base g) :=
    funext (mapOfEq_eq _ hb)
  rw [h]
  exact (MulEquiv.bijective _).comp
    (FundamentalGroup.map_homeomorph_bijective φ.toHomeomorph (base g))

/-- A diffeomorphism fixing the base point on the loops. -/
def loopAut (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g) :
    MulAut (LoopGroup g) :=
  MulEquiv.ofBijective (loopAction φ hb) (bijective_loopAction φ hb)

/-- The value of the automorphism. -/
theorem loopAut_apply (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hb : φ (base g) = base g)
    (γ : LoopGroup g) : loopAut φ hb γ = loopAction φ hb γ := rfl

/-- A homeomorphism equal to the diffeomorphism induces its automorphism. -/
theorem induces_loopAut {F : Surface g ≃ₜ Surface g} {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g}
    (hF : ∀ p, F p = φ p) (hb : φ (base g) = base g) :
    F.Induces (MonoidHom.id (LoopGroup g)) (loopAut φ hb) := by
  obtain rfl : F = φ.toHomeomorph := Homeomorph.ext hF
  exact ⟨(Path.refl (base g)).cast hb rfl, fun z => mapOfEq_eq _ hb z⟩

/-- The middle of a round band is the curve of the upper sheet round the holes. -/
theorem range_rangeCurve (h : i < j) (hj : j ≤ g) :
    (rangeCurve g h hj).range = roundCircle g i j := by
  have key : ∀ t, rangeCurve g h hj t = holesBand g i j (1 / 2 - t, 0) := fun t => by
    refine isEmbedding_incl.injective ?_
    rw [incl_rangeCurve h hj, incl_holesBand h hj]
    have hc : Real.cos (2 * Real.pi * (1 / 2 - t)) = -Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.cos_pi_sub]
    have hs : Real.sin (2 * Real.pi * (1 / 2 - t)) = Real.sin (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]
    simp only [rangePoint, rangePlane, roundPlane, roundRadius_zero, hc, hs]
    ring_nf
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (key t).symm⟩)
    (range_subset_iff.2 fun x => ⟨1 / 2 - x, ?_⟩)
  rw [key, show (1 : ℝ) / 2 - (1 / 2 - x) = x by ring]

/-- The circle round one hole is isotopic to its rim. -/
theorem isotopic_roundCircle_rimCircle (hk : k < g) :
    _root_.Surface.IsotopicWithCompactSupport (roundCircle g k (k + 1)) (rimCircle g k) := by
  obtain ⟨a, ha, hincl⟩ := exists_holeCircle (g := g) hk
  have hL : holeAt g k = some ⟨k, hk⟩ := dif_pos hk
  have hrange : a.range = rimCircle g k := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun p hp => ?_
    · refine ⟨by rw [hincl]; simp, ?_⟩
      rw [hL, hincl]
      simp [factor]
    · have hf := hp.2
      rw [hL] at hf
      simp [factor, sub_eq_zero] at hf
      set u : ℂ := ⟨incl p 0 - 3 * ((k : ℝ) + 1), incl p 1⟩
      obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = ⟨u, mem_sphere_zero_iff_norm.2 (by
          rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
          simp only [u]
          linarith)⟩ :=
        ⟨Complex.arg u / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
          exact Circle.exp_arg ⟨_, _⟩⟩
      have hcs := congrArg (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) ht
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Prod.mk.injEq, u] at hcs
      refine ⟨t, isEmbedding_incl.injective ?_⟩
      rw [hincl, hcs.1, hcs.2]
      ext l
      fin_cases l <;> simp [hp.1]
  obtain ⟨W, hW⟩ := exists_upperHom g
  have hu : ((prefixProd (loops g).x k)⁻¹ * prefixProd (loops g).x (k + 1))⁻¹ =
      (upperLoop g k)⁻¹ := by
    rw [prefixProd_succ, inv_mul_cancel_left]
    rfl
  have hne : (upperLoop g k)⁻¹ ≠ 1 := fun h => by
    have := (hW ⟨k, hk⟩).1
    rw [show (loops g).x k = upperLoop g k from rfl, inv_eq_one.1 h, map_one] at this
    exact FreeGroup.of_ne_one _ this.symm
  have h := loopRepresents_rangeCurve (g := g) (Nat.lt_succ_self k) (by omega)
  rw [hu] at h
  rw [← range_rangeCurve (Nat.lt_succ_self k) (by omega), ← hrange]
  exact Surface.isotopicWithCompactSupport_of_loopRepresents (leftOrientation g) _ a h ha
    (.inl (IsConj.refl _)) hne

/-- **The twist round consecutive holes.** A homeomorphism in the class of the left-handed twist
about the round circle, with its values on the loops. -/
theorem exists_roundTwist (h : i < j) (hj : j ≤ g) :
    ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (roundCircle g i j) (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a ∧
      (∀ l, a ((loops g).x l) = if i ≤ l ∧ l < j then
          ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)⁻¹ * (loops g).x l *
            ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)
        else (loops g).x l) ∧
      ∀ l, a ((loops g).s l) = if i ≤ l ∧ l < j then
          (loops g).s l * ((prefixProd (loops g).x i)⁻¹ * prefixProd (loops g).x j)
        else (loops g).s l := by
  obtain ⟨G, hG, hG0, hG1⟩ := exists_family_holesBand h hj 1
  have he := isAnnularBand_holesBand (g := g) h hj
  set f := toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1))
  set γ : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
    ⟨G 1, _root_.Surface.mem_homeoGroup_empty
      (Manifold.Orientation.homeomorphPreserves_of_family hG hG0)⟩
  have hF : ∀ p, ((γ * f : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g))) :
      Surface g ≃ₜ Surface g) p = twist g h hj 1 p := fun p => hG1 p
  refine ⟨γ * f, loopAut (twist g h hj 1) (twist_base h hj 1), ?_, induces_loopAut hF _,
    fun l => ?_, fun l => ?_⟩
  · have hcls : (QuotientGroup.mk f : _root_.Surface.HomeoMod (leftOrientation g)
        (∅ : Set (Surface g))) = QuotientGroup.mk (γ * f) :=
      Surface.HomeoMod.mk_eq_mk_of_family hG hG0 fun p => rfl
    rw [← hcls]
    exact isLeftDehnTwist_bandTwist he (isOrientationPreserving_holesBand h hj)
  · rw [loopAut_apply, loopAction_twist_x]
    simp only [zpow_neg, zpow_one]
  · rw [loopAut_apply, loopAction_twist_s]
    simp only [zpow_one]

/-- **The twist over a gap.** A homeomorphism in the class of the left-handed twist about the oval
over a gap, with its values on the loops. -/
theorem exists_ovalTwist (hk : k ≤ g) (hk0 : 0 < k) :
    ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      _root_.Surface.IsLeftDehnTwist (leftOrientation g) (gapOval g k) (QuotientGroup.mk F) ∧
      (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a ∧
      (∀ l, a ((loops g).x l) =
        if l + 1 = k then (loops g).x l * (((loops g).s (k - 1))⁻¹ * (loops g).s k)
        else if l = k then (((loops g).s (k - 1))⁻¹ * (loops g).s k)⁻¹ * (loops g).x l
        else (loops g).x l) ∧
      ∀ l, a ((loops g).s l) = (loops g).s l := by
  obtain ⟨e, he, hpos, -, hcore, hn⟩ := exists_gapTwist hk hk0
  obtain ⟨hb, hs, hx⟩ := hn (-1)
  refine ⟨toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1)),
    loopAut (bandTwist he (-1)) hb, ?_, induces_loopAut (fun _ => rfl) hb, fun l => ?_, hs⟩
  · rw [show gapOval g k = range fun u : ℝ => e (u, 0) from hcore.symm]
    exact isLeftDehnTwist_bandTwist he hpos
  · rw [loopAut_apply, hx]
    simp only [neg_neg, zpow_one, zpow_neg]

/-- **The twists of the configuration act as a chain.** -/
theorem exists_chainTwists (hg : 2 ≤ g) :
    ∃ (F : ℕ → _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : ℕ → MulAut (LoopGroup g)),
      (∀ n ≤ 2 * g,
        _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g n) (QuotientGroup.mk (F n)) ∧
        (F n : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) (a n)) ∧
      _root_.Surface.Wajnryb.IsChainAction g (loops g) a := by
  have key : ∀ n, ∃ (F : _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)))
      (a : MulAut (LoopGroup g)),
      (n ≤ 2 * g → _root_.Surface.IsLeftDehnTwist (leftOrientation g) (stdCurve g n)
          (QuotientGroup.mk F) ∧ (F : Surface g ≃ₜ Surface g).Induces (MonoidHom.id _) a) ∧
      (n = 0 → (∀ l, a ((loops g).x l) = if l < 2 then
            ((loops g).x 0 * (loops g).x 1)⁻¹ * (loops g).x l * ((loops g).x 0 * (loops g).x 1)
          else (loops g).x l) ∧
        ∀ l, a ((loops g).s l) =
          if l < 2 then (loops g).s l * ((loops g).x 0 * (loops g).x 1) else (loops g).s l) ∧
      (∀ k < g, n = 2 * k + 1 → (∀ l, a ((loops g).x l) = (loops g).x l) ∧
        ∀ l, a ((loops g).s l) =
          if l = k then (loops g).s l * (loops g).x l else (loops g).s l) ∧
      ∀ k < g, n = 2 * k + 2 → (∀ l, a ((loops g).x l) =
          if l = k then (loops g).x l * (((loops g).s k)⁻¹ * (loops g).s (k + 1))
          else if l = k + 1 then
            (((loops g).s k)⁻¹ * (loops g).s (k + 1))⁻¹ * (loops g).x l
          else (loops g).x l) ∧
        ∀ l, a ((loops g).s l) = (loops g).s l := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_roundTwist (g := g) (show 0 < 2 by norm_num) hg
      have hm : (prefixProd (loops g).x 0)⁻¹ * prefixProd (loops g).x 2 =
          (loops g).x 0 * (loops g).x 1 := by
        rw [prefixProd_succ, prefixProd_succ, prefixProd_zero, one_mul, inv_one, one_mul]
      refine ⟨F, a, fun _ => ⟨h1, h2⟩, fun _ => ⟨fun l => ?_, fun l => ?_⟩,
        fun k _ h => by omega, fun k _ h => by omega⟩
      · simp only [hx, hm, zero_le, true_and]
      · simp only [hs, hm, zero_le, true_and]
    rcases Nat.lt_or_ge (2 * g) n with hbig | hle
    · exact ⟨1, 1, fun h => by omega, fun h => by omega, fun k hk h => by omega,
        fun k hk h => by omega⟩
    rcases stdCurve_cases g hn with ⟨m, rfl, e⟩ | ⟨m, hm, rfl, e⟩
    · have hmg : m < g := by omega
      obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_roundTwist (Nat.lt_succ_self m) hmg
      have hp : (prefixProd (loops g).x m)⁻¹ * prefixProd (loops g).x (m + 1) =
          (loops g).x m := by rw [prefixProd_succ, inv_mul_cancel_left]
      refine ⟨F, a, fun _ => ⟨e ▸ h1.of_isotopic (isotopic_roundCircle_rimCircle hmg), h2⟩,
        fun h => by omega, fun k hk h => ?_, fun k hk h => by omega⟩
      obtain rfl : k = m := by omega
      refine ⟨fun l => ?_, fun l => ?_⟩
      · rw [hx, hp]
        split_ifs with hl
        · obtain rfl : l = k := by omega
          group
        · rfl
      · rw [hs, hp]
        by_cases hl : l = k
        · subst hl
          rw [if_pos ⟨le_rfl, Nat.lt_succ_self l⟩, if_pos rfl]
        · rw [if_neg (show ¬(k ≤ l ∧ l < k.succ) by omega), if_neg hl]
    · obtain ⟨F, a, h1, h2, hx, hs⟩ := exists_ovalTwist (g := g) (k := m) (by omega) hm
      refine ⟨F, a, fun _ => ⟨e ▸ h1, h2⟩, fun h => by omega, fun k hk h => by omega,
        fun k hk h => ?_⟩
      obtain rfl : m = k + 1 := by omega
      refine ⟨fun l => ?_, hs⟩
      simp only [hx, Nat.add_sub_cancel, Nat.add_right_cancel_iff]
  choose F a h1 h0 hodd heven using key
  refine ⟨F, a, h1,
    { s_top := loops_s_eq_one le_rfl
      odd_x := fun k hk l _ => (hodd _ k hk rfl).1 l
      odd_s := fun k hk l _ => (hodd _ k hk rfl).2 l
      even_x := fun k hk l _ => (heven _ k hk rfl).1 l
      even_s := fun k hk l _ => (heven _ k hk rfl).2 l
      zero_x := fun l _ => (h0 0 rfl).1 l
      zero_s := fun l _ => (h0 0 rfl).2 l }⟩

end FurtherProofs.DInvariant.Canon.StandardSurface

end
