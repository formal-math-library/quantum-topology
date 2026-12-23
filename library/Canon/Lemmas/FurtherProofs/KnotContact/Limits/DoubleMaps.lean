/-
The maps of discs with two positive punctures among the discs of a setting with the same ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Sides
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleScaled
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleSides
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Maps

/-!
# The maps of discs with two positive punctures

The discs of a kind with a second positive puncture are discs of a setting of compactness with their
classes.  A symmetry does not exchange the two positive ends.  So discs that are the same have the
same word.

## Main results

* `KnotContact.Compactness.IsDoubleDisc.isPure`: the letters of discs with sides.
* `KnotContact.Compactness.IsDoubleDisc.eq_of_move`: symmetries between such discs.
* `KnotContact.DiscKind.IsRealisedDouble.mem_maps_iff`: the discs with one word.
* `KnotContact.DiscKind.IsRealisedDouble.isOpenPart`: near a disc all discs with its ends have its
  word.
* `KnotContact.DiscKind.IsRealisedDouble.exists_of_isSame`: discs that are the same.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- Equal lists have equal last elements, and so are the rest. -/
private theorem snoc_eq {A B C : Type*} {y : C → B} (hy : Function.Injective y) {k k' : ℕ}
    {b : Fin k → A} {b' : Fin k' → A} {d d' : A} {c : Fin k → C} {c' : Fin k' → C} {f f' : B}
    (h : (⟨k' + 1, Fin.snoc b' d', Fin.snoc (fun i => y (c' i)) f'⟩ :
      Σ k, (Fin k → A) × (Fin k → B)) = ⟨k + 1, Fin.snoc b d, Fin.snoc (fun i => y (c i)) f⟩) :
    d' = d ∧ f' = f ∧ (⟨k', b', c'⟩ : Σ k, (Fin k → A) × (Fin k → C)) = ⟨k, b, c⟩ := by
  obtain rfl : k' = k := Nat.succ_injective (congrArg Sigma.fst h)
  obtain ⟨h1, h2⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 h1
  obtain ⟨h3, rfl⟩ := Fin.snoc_inj.1 h2
  obtain rfl : c' = c := funext fun i => hy (congrFun h3 i)
  exact ⟨rfl, rfl, rfl⟩

/-- A change of coordinates acts on all punctures. -/
private theorem snoc_affine {k : ℕ} (b : Fin k → ℝ) (d x a : ℝ) :
    (fun i => ((Fin.snoc b d : Fin (k + 1) → ℝ) i - x) / a) =
      Fin.snoc (fun i => (b i - x) / a) ((d - x) / a) :=
  Fin.comp_snoc (fun y => (y - x) / a) b d

namespace Compactness

section

variable {k k' : ℕ} {b : Fin k → ℝ} {b' : Fin k' → ℝ} {d d' : ℝ} {c c' f f' : ι} {e : Fin k → ι}
  {e' : Fin k' → ι} {u u' : ℂ → Phase} {s : ℝ}

/-- The left edge of the cylinder at infinity is on the conormal. -/
theorem IsDoubleDisc.map_neg_one_mem (h : IsSetting 𝒯 L R V)
    (hu : IsDoubleDisc K p T L R V b d c e f u) : V.map c (-1) ∈ conormalCone K := by
  refine hu.2.1.map_neg_one_mem h (isLagrangianCone_conormalCone K) ?_
  filter_upwards [eventually_all.2 fun i => eventually_lt_atBot
    ((Fin.snoc b d : Fin (k + 1) → ℝ) i)] with t ht
  exact hu.2.2.left t (ht _) fun i => (ht i).ne

/-- **The letters of a disc with sides are pure.** -/
theorem IsDoubleDisc.isPure (h : IsSetting 𝒯 L R V)
    (hu : IsDoubleDisc K p T L R V b d c e f u) (i : Fin k) : IsPure K V (e i) := fun t ht => by
  have h1 : Tendsto (fun r : ℝ => (Fin.snoc b d : Fin (k + 1) → ℝ) i.castSucc + r * t) (𝓝[>] 0)
      (𝓝[≠] ((Fin.snoc b d : Fin (k + 1) → ℝ) i.castSucc)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by
      simp [hr.ne', ht]⟩
    have h2 : Continuous fun r : ℝ => (Fin.snoc b d : Fin (k + 1) → ℝ) i.castSucc + r * t := by
      fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := hu.2.1.map_mem h i.castSucc (isLagrangianCone_conormalCone K) ht <| by
    filter_upwards [h1.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (hu.1 (Fin.castSucc_lt_last i)))), h1.eventually (nhdsNE_le_cofinite _
        (finite_range (Fin.snoc b d : Fin (k + 1) → ℝ)).compl_mem_cofinite)] with r h2 h3
    exact hu.2.2.left _ h2 fun j hj => h3 ⟨j, hj.symm⟩
  rwa [Fin.snoc_castSucc] at h2

/-- Discs with two positive ends in affine coordinates, with their covectors scaled. -/
theorem IsDoubleDisc.comp_affine (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : IsDoubleDisc K p T L R V b d c e f u) {a : ℝ} (ha : 0 < a) (x : ℝ) (hs : 0 < s) :
    IsDoubleDisc K p (T.scale s⁻¹) L R V (fun i => (b i - x) / a) ((d - x) / a) c e f
      fun z => KnotContact.scaleFibre s (u (x + a * z)) := by
  rw [IsDoubleDisc, ← snoc_affine]
  have h2 (t : ℝ) (ht : ∀ i, t ≠ ((Fin.snoc b d : Fin (k + 1) → ℝ) i - x) / a) (i : Fin (k + 1)) :
      x + a * t ≠ (Fin.snoc b d : Fin (k + 1) → ℝ) i := fun h3 => ht i (by
    rw [← h3, add_sub_cancel_left, mul_div_cancel_left₀ _ ha.ne'])
  refine ⟨fun i j hij => ?_, hu.2.1.comp_affine h hT ha x hs, hu.2.2.action_neg, hu.2.2.action_pos,
    fun t h3 h4 => ?_, fun t h3 h4 => ?_⟩
  · exact (div_lt_div_iff_of_pos_right ha).2 (sub_lt_sub_right (hu.1 hij) x)
  · rw [div_lt_iff₀' ha, sub_lt_iff_lt_add'] at h3
    exact_mod_cast (isLagrangianCone_fibreCone p).scale_mem _ (hu.2.2.right _ h3 (h2 t h4)) _ hs
  · rw [lt_div_iff₀' ha, lt_sub_iff_add_lt'] at h3
    exact_mod_cast (isLagrangianCone_conormalCone K).scale_mem _ (hu.2.2.left _ h3 (h2 t h4)) _ hs

/-- Discs with two positive ends that agree up to a symmetry have the same ends. -/
theorem IsDoubleDisc.eq_of_move (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hKp : Disjoint (conormalCone K) (fibreCone p)) (hc' : 0 < V.action c') (hs : 0 < s)
    (hu : IsDoubleDisc K p T L R V b d c e f u)
    (hu' : IsDoubleDisc K p (T.scale s⁻¹) L R V b' d' c' e' f' u') {g : SL(2, ℝ)}
    (hg : ∀ z : ℍ, u' z = KnotContact.scaleFibre s (u ↑(g • z))) :
    g 1 0 = 0 ∧ c' = c ∧ f' = f ∧ d' = (d - g 0 0 * g 0 1) / g 0 0 ^ 2 ∧
      (⟨k', b', e'⟩ : Σ k, (Fin k → ℝ) × (Fin k → ι)) =
        ⟨k, fun i => (b i - g 0 0 * g 0 1) / g 0 0 ^ 2, e⟩ := by
  have hg0 := hu.2.2.apply_eq_zero h hT (isLagrangianCone_fibreCone p) hKp hu.2.1 hs hu'.2.1 hc'
    (hu'.map_neg_one_mem h) hg
  obtain ⟨ha, hga⟩ := coe_smul_eq hg0
  have hw := hu.comp_affine h hT ha (g 0 0 * g 0 1) hs
  obtain ⟨h1, h2⟩ := IsEndDisc.unique h (.refl _) hw.1 hu'.1 hw.2.1 hu'.2.1 fun z =>
    ((hg z).trans (by rw [hga])).symm
  obtain ⟨h3, h4, h5⟩ := snoc_eq (y := id) Function.injective_id h2
  exact ⟨hg0, h1, h4, h3, h5⟩

end

end Compactness

namespace DiscKind.IsRealisedDouble

variable {F : ι → S.FramedChord} {flip : ι → ι} {X Y : Type} {𝒟 : DiscKind (X × X) Y}
  {second : 𝒟.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X} {m : ℤ} {k : ℕ}
  {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {c : Fin k → Y} {v : HalfMap}

/-- The maps of discs with one word, as discs of the setting with their classes. -/
theorem mem_maps_iff (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) :
    v ∈ 𝒟.maps a (alternatingWord β c) m ↔ ∃ (b : Fin k → ℝ) (b' : ℝ) (u : ℂ → Phase)
      (A : Fin (k + 1 + 1) → Fin 3 → ℤ),
        IsDoubleDisc K p T L R V b b' (x a.1) (fun i => y (c i)) (flip (x a.2)) u ∧
        (∀ z : ℍ, v z = u z) ∧ S.HasClasses u (Fin.snoc b b' : Fin (k + 1) → ℝ)
          (fun i => F ((Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι) i))
          (F (x a.1)) A ∧ (β = fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) ∧ m = 0 := by
  constructor
  · rintro ⟨D, β', rfl, hD, hw, rfl⟩
    cases alternatingWord_injective hw
    obtain ⟨u, hu, hdisc, harcs⟩ := h𝒟.exists_isDoubleDisc D
    obtain ⟨A, hA⟩ := (harcs _ _).1 hD
    exact ⟨_, _, u, A, hdisc, hu, hA⟩
  · rintro ⟨b, b', u, A, hu, hvu, hA, rfl, rfl⟩
    obtain ⟨D, rfl, hD, rfl, hDu⟩ := h𝒟.exists_disc hu
    cases hD
    obtain ⟨u', hu', hdisc', harcs⟩ := h𝒟.exists_isDoubleDisc D
    exact ⟨D, _, rfl, (harcs _ _).2 ⟨A, hA.congr fun z => hu.2.1.eq_of_eq hdisc'.2.1 fun z =>
      (hDu z).symm.trans (hu' z), rfl, rfl⟩, rfl,
        ContinuousMap.ext fun z => (hDu z).trans (hvu z).symm⟩

/-- A symmetry keeps the word of a disc if it fixes infinity, and else there is no such disc. -/
theorem move_mem_maps_iff (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hKp : Disjoint (conormalCone K) (fibreCone p))
    (hv : v ∈ 𝒟.maps a (alternatingWord β c) m) (g : SL(2, ℝ))
    {s : ℝˣ} (hs : s ∈ 𝒟.scalings) :
    HalfMap.move g s v ∈ 𝒟.maps a (alternatingWord β c) m ↔ g 1 0 = 0 := by
  obtain ⟨hs0, hsT⟩ := h𝒟.hasScalings.isSame_scale hs
  obtain ⟨b, b', u, A, hu, hvu, hA, hβm⟩ := h𝒟.mem_maps_iff.1 hv
  refine ⟨fun hgv => ?_, fun hg => ?_⟩
  · obtain ⟨d, d', u', A', hu', hvu', -⟩ := h𝒟.mem_maps_iff.1 hgv
    refine (hu.eq_of_move h hT hKp (h𝒟.action_pos.1 _) hs0 (hsT.symm.isDoubleDisc hu')
      fun z => ?_).1
    rw [← hvu', scaleFibre, ← hvu]
    rfl
  · obtain ⟨ha, hga⟩ := coe_smul_eq hg
    refine h𝒟.mem_maps_iff.2 ⟨_, _, _, A, hsT.isDoubleDisc
      (hu.comp_affine h hT ha (g 0 0 * g 0 1) hs0), fun z => ?_, ?_, hβm⟩
    · rw [← hga, scaleFibre, ← hvu]
      rfl
    · have h1 := (LinkCoordinates.hasClasses_affine (s := g 0 0 * g 0 1) ha hs0).2 hA
      rwa [snoc_affine] at h1

/-- Discs with the ends of a disc with sides have sides. -/
private theorem exists_snoc_eq (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (h : IsFramedSetting 𝒯 L R V F) (hv : v ∈ 𝒟.maps a (alternatingWord β c) m)
    {b : Fin (k + 1) → ℝ} (hb : StrictMono b) {u : ℂ → Phase} (hu : IsEndDisc T L R V b (x a.1)
      (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι) u) :
    ∃ (q : Fin k → ℝ) (q' : ℝ), b = Fin.snoc q q' ∧
      IsDoubleDisc K p T L R V q q' (x a.1) (fun i => y (c i)) (flip (x a.2)) u := by
  obtain ⟨_, _, _, _, hw, -⟩ := h𝒟.mem_maps_iff.1 hv
  rw [← Fin.snoc_init_self b] at hb hu
  exact ⟨_, _, (Fin.snoc_init_self b).symm,
    hw.of_isEndDisc h hb hu fun i => ⟨h𝒟.action_pos.2 _, hw.isPure h.toIsSetting i⟩⟩

/-- **Near a disc all discs with its ends have its word.** -/
theorem isOpenPart (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hKp : Disjoint (conormalCone K) (fibreCone p)) :
    IsOpenPart 𝒟.scalings (𝒟.maps a (alternatingWord β c) m)
      (cylinderMaps T L R V (x a.1)
        (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι)) where
  subset v hv := by
    obtain ⟨b, b', u, -, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
    exact ⟨_, u, hu.1, hu.2.1, hvu⟩
  eventually_mem v hv := by
    by_contra hcon
    obtain ⟨v', hv', hmem⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
    choose b' u' hb' hu' hvu' using fun n => (hmem n).2
    obtain ⟨b, d, u, A, hu, hvu, hA, hβm⟩ := h𝒟.mem_maps_iff.1 hv
    have h1 := h.tendstoDisc (fun n => ⟨hT, hu' n⟩) ⟨hT, hu.2.1⟩
      (Target.tendstoTarget_of_isSame fun _ => .refl T)
      (fun n i j hij => hb' n (hu.1.lt_iff_lt.1 hij))
      ((Gluing.tendstoLocallyUniformlyOn_iff_tendsto (fun n z => (hvu' n z).symm) hvu).2
        (hv'.mono_right nhdsWithin_le_nhds))
    obtain ⟨n, hn⟩ := (LinkCoordinates.HasClasses.of_tendstoDisc hu.1 (h.isFramedDisc hu.2.1) hA
      (fun n => h.isFramedDisc (hu' n)) h1).exists
    obtain ⟨q, q', hq, hdisc⟩ := h𝒟.exists_snoc_eq h hv (hb' n) (hu' n)
    rw [hq] at hn
    exact (hmem n).1 (h𝒟.mem_maps_iff.2 ⟨q, q', _, A, hdisc, hvu' n, hn, hβm⟩)
  move_mem g s hs v hv hgv := by
    obtain ⟨hs0, hsT⟩ := h𝒟.hasScalings.isSame_scale hs
    obtain ⟨b, d, u, A, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
    obtain ⟨b', u', hb', hu', hvu'⟩ := hgv
    obtain ⟨q, q', -, hdisc⟩ := h𝒟.exists_snoc_eq h hv hb' hu'
    refine (h𝒟.move_mem_maps_iff h.toIsSetting hT hKp hv g hs).2 (hu.eq_of_move h.toIsSetting hT
      hKp (h𝒟.action_pos.1 _) hs0 (hsT.symm.isDoubleDisc hdisc) fun z => ?_).1
    rw [← hvu', scaleFibre, ← hvu]
    rfl

/-- Discs that agree on the open half plane have one word. -/
private theorem word_eq (h : IsFramedSetting 𝒯 L R V F) {k k' : ℕ} {b : Fin k → ℝ}
    {b' : Fin k' → ℝ} {c : Fin k → Y} {c' : Fin k' → Y}
    (hbc : (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩) {d d' : ℝ} (hd : d' = d)
    {i j : ι} (hb' : StrictMono (Fin.snoc b' d' : Fin (k' + 1) → ℝ)) {u u' : ℂ → Phase}
    (hu : IsEndDisc T L R V (Fin.snoc b d : Fin (k + 1) → ℝ) i
      (Fin.snoc (fun i => y (c i)) j : Fin (k + 1) → ι) u)
    (hu' : IsEndDisc T L R V (Fin.snoc b' d' : Fin (k' + 1) → ℝ) i
      (Fin.snoc (fun i => y (c' i)) j : Fin (k' + 1) → ι) u') (huu' : ∀ z : ℍ, u z = u' z)
    {A : Fin (k + 1 + 1) → Fin 3 → ℤ} {A' : Fin (k' + 1 + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses u (Fin.snoc b d : Fin (k + 1) → ℝ)
      (fun l => F ((Fin.snoc (fun i => y (c i)) j : Fin (k + 1) → ι) l)) (F i) A)
    (hA' : S.HasClasses u' (Fin.snoc b' d' : Fin (k' + 1) → ℝ)
      (fun l => F ((Fin.snoc (fun i => y (c' i)) j : Fin (k' + 1) → ι) l)) (F i) A') :
    alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) c =
      alternatingWord (fun j => ofAdd (A' j.castSucc 0, A' j.castSucc 1)) c' := by
  cases hbc
  subst hd
  obtain ⟨h1, -⟩ := h.eq_of_hasClasses (κ := 0) hu' hb' (.inl rfl)
    (hA.congr fun z => hu.eq_of_eq hu' huu') hA'
  exact congrArg (alternatingWord · _) (funext fun j => by rw [(h1 _).1, (h1 _).2])

/-- Discs that are the same have the same chords, words and exponents, and corresponding
punctures. -/
theorem exists_of_isSame {back : HalfMap → HalfMap}
    (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y) (hf : IsFlip V F flip)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) {D E : 𝒟.Disc} (hDE : 𝒟.IsSame D E) :
    𝒟.top E = 𝒟.top D ∧ (∀ β β' m m', 𝒟.HasArcs D β m → 𝒟.HasArcs E β' m' →
      alternatingWord β (𝒟.chord D) = alternatingWord β' (𝒟.chord E) ∧ m = m') ∧
      ∃ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟.scalings ∧ g 1 0 = 0 ∧
        back (𝒟.map E) = HalfMap.move g s (back (𝒟.map D)) ∧
        second E = (second D - g 0 0 * g 0 1) / g 0 0 ^ 2 ∧
        (⟨𝒟.arity E, 𝒟.puncture E, 𝒟.chord E⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) =
          ⟨𝒟.arity D, fun i => (𝒟.puncture D i - g 0 0 * g 0 1) / g 0 0 ^ 2, 𝒟.chord D⟩ := by
  obtain ⟨g, s, hs, hDE⟩ := hDE
  have hback : back (𝒟.map E) = HalfMap.move g s (back (𝒟.map D)) := by rw [← hDE, h𝒟.back_move]
  obtain ⟨hs0, hsT⟩ := h𝒟.hasScalings.isSame_scale hs
  obtain ⟨u, hu, ⟨hb, hdisc, -⟩, harcs⟩ := h𝒟.exists_isDoubleDisc D
  obtain ⟨u', hu', ⟨hb', hdisc', -⟩, harcs'⟩ := h𝒟.exists_isDoubleDisc E
  have huu' (z : ℍ) : u' z = scaleFibre s (u ↑(g • z)) := by
    rw [← hu', hback, scaleFibre, ← hu]
    rfl
  -- the positive ends are of different sorts
  have hg : g 1 0 = 0 := by
    by_contra h0
    obtain ⟨i, -, hi⟩ := hdisc.exists_flip_eq h.toIsSetting hf.map_flip hf.action_flip hT hs0
      (hsT.symm.isEndDisc hdisc') (h𝒟.action_pos.1 _) huu' h0
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, hf.involutive] at hi
      exact h𝒟.top_ne E D (h𝒟.injective.1 hi).symm
    | cast i =>
      rw [Fin.snoc_castSucc] at hi
      have h1 := hf.action_flip (y (𝒟.chord D i))
      rw [hi] at h1
      linarith [h𝒟.action_pos.1 (𝒟.top E).1, h𝒟.action_pos.2 (𝒟.chord D i)]
  obtain ⟨ha, hga⟩ := coe_smul_eq hg
  have hdisc₁ := hsT.isEndDisc (hdisc.comp_affine h.toIsSetting hT ha (g 0 0 * g 0 1) hs0)
  have huu₁ (z : ℍ) : scaleFibre s (u ((g 0 0 * g 0 1 : ℝ) + (g 0 0 ^ 2 : ℝ) * z)) = u' z :=
    ((huu' z).trans (by rw [hga])).symm
  obtain ⟨htop, hlist⟩ := IsEndDisc.unique h.toIsSetting (.refl T) (fun i j hij =>
    (div_lt_div_iff_of_pos_right ha).2 (sub_lt_sub_right (hb hij) _)) hb' hdisc₁ hdisc' huu₁
  rw [snoc_affine] at hlist
  obtain ⟨hsecond, hlast, hlist⟩ := snoc_eq h𝒟.injective.2 hlist
  have htop' : 𝒟.top E = 𝒟.top D := Prod.ext (h𝒟.injective.1 htop)
    (h𝒟.injective.1 (hf.involutive.injective hlast))
  refine ⟨htop', fun β β' m m' hD hE => ?_, g, s, hs, hg, hback, hsecond, hlist⟩
  obtain ⟨A, hA, rfl, rfl⟩ := (harcs _ _).1 hD
  obtain ⟨A', hA', rfl, rfl⟩ := (harcs' _ _).1 hE
  rw [htop'] at hdisc' hA'
  have hA₁ := (LinkCoordinates.hasClasses_affine (s := g 0 0 * g 0 1) ha hs0).2 hA
  rw [snoc_affine] at hA₁ hdisc₁
  exact ⟨word_eq h hlist hsecond hb' hdisc₁ hdisc' huu₁ hA₁ hA', rfl⟩

end DiscKind.IsRealisedDouble

end KnotContact
