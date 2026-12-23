import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composition
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Reparametrisation

/-!
# Isomorphisms of the bundles of framed maps

The bundle of a framed map `f` from a region `D` to a region `M` is the constructible bundle over
the interval `[0, 1]` whose special fibre is `M`, whose generic fibre is `D`, and in which
`D × (0, 1]` is glued to `M` along the link `f.U ⊆ D` by `f`.  Its resolution along `M` is the part
of `D × [0, 1]` that at time `0` consists of `f.U`.

An isomorphism of two such bundles that is the identity on `M` and at time `1` is an isomorphism of
the resolutions over the interval, with a homotopy of the framings, that at time `0` carries the
one framed map to the other.  Every isomorphism slides to an identity: at the slide `κ` it does at
time `t` what it did at time `(1 - κ) t + κ`.

## Main definitions

* `HigherFusion.Region.resolution D U`: the part of `D × [0, 1]` with `U` at time `0`.
* `HigherFusion.Region.IsBundleChain f h H`: the maps `h i j` are compatible isomorphisms of the
  bundles of the framed maps `f i`.

## Main results

* `HigherFusion.Region.IsBundleChain.slide`
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (line IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {D M : Region P}

/-- The part of `D × [0, 1]` which at time `0` consists of `U`. -/
def resolution (D : Region P) (U : Set P.Space) : Region (P.prod line) where
  space := {x | (x.1, x.2.1) ∈ D.space ∧ x.2.2 ∈ Icc 0 1 ∧ (x.2.2 = 0 → (x.1, x.2.1) ∈ U)}
  wall := {x | (x.1, x.2.1) ∈ D.wall}
  box := {x | (x.1, x.2.1) ∈ D.box}

/-- The conditions on `n + 1` framed maps `f i` and maps `h i j` of the resolutions of their
bundles, with homotopies of frames `H i j`, to be compatible isomorphisms of these bundles, the
identity on the special fibre and at time `1`. -/
structure IsBundleChain {n : ℕ} (f : Fin (n + 1) → Map D M)
    (h : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → Fin 3 → ℝ)
    (H : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  isFramedMap : ∀ i j, IsFramedMap (resolution D (f i).U) (resolution D (f j).U)
    (resolution D (f i).U).space (h i j) (H i j)
  refl : ∀ i, ∀ x ∈ (resolution D (f i).U).space, h i i x = x.1 ∧ ∀ u, H i i x u = 1
  trans : ∀ i j k, ∀ x ∈ (resolution D (f i).U).space, h j k (h i j x, x.2) = h i k x ∧
    ∀ u, H j k (h i j x, x.2) u * H i j x u = H i k x u
  generic : ∀ i j, ∀ x ∈ D.space, h i j (x.1, x.2, 1) = x.1 ∧ ∀ u, H i j (x.1, x.2, 1) u = 1
  special : ∀ i j, ∀ x ∈ (f i).U, (f j).ψ (h i j (x.1, x.2, 0), x.2) = (f i).ψ x ∧
    ∀ u, (f j).frame (h i j (x.1, x.2, 0), x.2) u * H i j (x.1, x.2, 0) u = (f i).frame x u

/-- The parameter and the time at which the slide `κ` looks. -/
def slidePoint (g : Q.Point → P.Point) (κ : Q.Point → ℝ) (x : (Q.prod line).Space) :
    (P.prod line).Space :=
  (x.1, g x.2.1, (1 - κ x.2.1) * x.2.2 + κ x.2.1)

/-- The open part of a slid framed map: `k` is the map of its resolution to that of `f`. -/
def slideSet (f f' : Map D M) (k : (P.prod line).Space → Fin 3 → ℝ) (g : Q.Point → P.Point)
    (κ : Q.Point → ℝ) : Set Q.Space :=
  {y | (y.1, g y.2, κ y.2) ∈ (resolution D f'.U).space ∧ (k (y.1, g y.2, κ y.2), g y.2) ∈ f.U}

/-- Framed maps depend on their source only near their open part. -/
theorem IsFramedMap.congr_source {R R' K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
    {F : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (h : IsFramedMap R K U ψ F)
    (hw : R'.wall = R.wall) (hb : R'.box = R.box) {O : Set P.Space} (hO : IsOpen O) (hU : U ⊆ O)
    (hR : O ∩ R'.space = O ∩ R.space) : IsFramedMap R' K U ψ F where
  exists_isOpen := by
    obtain ⟨O', hO', h'⟩ := h.exists_isOpen
    refine ⟨O' ∩ O, hO'.inter hO, ?_⟩
    rw [inter_assoc, hR, inter_left_comm, ← h', inter_eq_right.2 hU]
  hasFDerivWithinAt x hx := by
    have ht : {y | (y, x.2) ∈ O} ∈ nhds x.1 :=
      (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hU hx)
    rw [← hasFDerivWithinAt_inter ht]
    exact (h.hasFDerivWithinAt x hx).mono fun y hy => (hR.le ⟨hy.2, hy.1⟩).2
  eq_zero := h.eq_zero
  mapsTo := h.mapsTo
  contDiffOn := h.contDiffOn
  continuousOn := h.continuousOn
  det_pos := h.det_pos
  frame_one := h.frame_one
  submersion := h.submersion
  singular := h.singular
  cut x hx hxR := h.cut x hx (hw.le hxR)
  bounded L hL := h.bounded L (hb ▸ hL)
  proper L hL := h.proper L (hb ▸ hL)

/-- The framed map at whose bundle an isomorphism ends when it has slid by `κ`: the map `k` at time
`κ`, followed by `f`. -/
theorem isFramedMap_slide {f f' : Map D M} {k : (P.prod line).Space → Fin 3 → ℝ}
    {K : (P.prod line).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hk : IsFramedMap (resolution D f'.U) (resolution D f.U) (resolution D f'.U).space k K)
    {g : Q.Point → P.Point} (hg : IsSmooth g) {κ : Q.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, κ s ∈ Icc 0 1) :
    IsFramedMap (D.pull g) (M.pull g) (slideSet f f' k g κ)
      ((slideSet f f' k g κ).indicator fun y => f.ψ (k (y.1, g y.2, κ y.2), g y.2))
      ((slideSet f f' k g κ).indicator fun y u => f.frame (k (y.1, g y.2, κ y.2), g y.2) u *
        K (y.1, g y.2, κ y.2) u) := by
  let a := Map.pull ⟨_, _, _, hk⟩ (fun s => (g s, κ s)) (hg.prodMk hκ)
  obtain ⟨O, hO, hU⟩ := (f.pull g hg).isFramedMap.exists_isOpen
  obtain ⟨O', hO', hU'⟩ := (f'.pull g hg).isFramedMap.exists_isOpen
  let b : Map ((resolution D f.U).pull fun s => (g s, κ s)) (M.pull g) :=
    ⟨_, _, _, (f.pull g hg).isFramedMap.congr_source rfl rfl hO (hU.trans_subset inter_subset_left)
      (Set.ext fun x =>
        ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, h₀ _, fun _ => hU.ge hx⟩⟩)⟩
  have hOκ : IsOpen {x : Q.Space | κ x.2 ≠ 0} :=
    isOpen_ne_fun (hκ.continuous.comp' continuous_snd) continuous_const
  refine (Map.isFramedMap_comp a b).congr_source rfl rfl (hOκ.union hO') (fun x hx => ?_)
    (Set.ext fun x => ⟨fun hx => ⟨hx.1, hx.2, h₀ _, fun h => ?_⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩)
  · by_cases h : κ x.2 = 0
    · exact .inr (hU'.le (hx.1.2.2 h)).1
    · exact .inl h
  · exact hU'.ge ⟨hx.1.resolve_left fun h' => h' h, hx.2⟩

/-- A framed map of a whole region restricts to smaller regions that correspond under it. -/
theorem IsFramedMap.restrict {R K : Region P} {ψ : P.Space → Fin 3 → ℝ}
    {F : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hf : IsFramedMap R K R.space ψ F)
    {S T : Set P.Space} (hS : S ⊆ R.space) (hT : T ⊆ K.space)
    (h : ∀ x ∈ R.space, (ψ x, x.2) ∈ T ↔ x ∈ S) :
    IsFramedMap ⟨S, R.wall, R.box⟩ ⟨T, K.wall, K.box⟩ S (S.indicator ψ) (S.indicator F) := by
  have hψ : ∀ x ∈ S, S.indicator ψ x = ψ x := fun x hx => indicator_of_mem hx ψ
  have hF : ∀ x ∈ S, S.indicator F x = F x := fun x hx => indicator_of_mem hx F
  constructor
  · exact ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  · exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  · exact fun x hx => (hψ x hx).symm ▸ (h x (hS hx)).2 hx
  · exact (hf.contDiffOn.mono fun v hv => hS hv).congr fun v hv => hψ _ hv
  · exact (hf.continuousOn.mono fun z hz => ⟨hS hz.1, hz.2⟩).congr
      fun z hz => congrFun (hF _ hz.1) z.2
  · intro x hx
    rw [hF x hx]
    exact ((hf.hasFDerivWithinAt x (hS hx)).mono fun y hy => hS hy).congr
      (fun y hy => hψ _ hy) (hψ x hx)
  · exact fun x hx => (hF x hx).symm ▸ hf.det_pos x (hS hx)
  · exact fun x hx => (hF x hx).symm ▸ hf.frame_one x (hS hx)
  · exact fun x hx => (hF x hx).symm ▸ hf.submersion x (hS hx)
  · exact fun x hx => (hF x hx).symm ▸ (hψ x hx).symm ▸ hf.singular x (hS hx)
  · exact fun x hx => (hF x hx).symm ▸ (hψ x hx).symm ▸ hf.cut x (hS hx)
  · intro L hL hLc
    obtain ⟨L', hL', hLc', h'⟩ := hf.bounded L hL hLc
    exact ⟨L', hL', hLc', fun x hx hxL => (hψ x hx).symm ▸ h' x (hS hx) hxL⟩
  · intro L hL hLc W hW hWc
    refine (congrArg IsCompact (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)).mp
      (hf.proper L hL hLc W (hW.trans hT) hWc)
    · have hx' := (h x hx.1).1 (hW hx.2.2)
      exact ⟨hx', hx.2.1, (hψ x hx').symm ▸ hx.2.2⟩
    · exact ⟨hS hx.1, hx.2.1, hψ x hx.1 ▸ hx.2.2⟩

/-- The parameter and the time at which a slide looks depend smoothly on the parameter and the
time. -/
theorem isSmooth_slidePoint {g : Q.Point → P.Point} (hg : IsSmooth g) {κ : Q.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) :
    IsSmooth (P := Q.prod line) (Q := P.prod line) fun s => (slidePoint g κ (0, s)).2 :=
  have h : ContDiff ℝ ∞ fun v : Q.Vec × ℝ => κ (Q.retract v.1) :=
    hκ.comp (isSmooth_fst (Q := line))
  (hg.comp isSmooth_fst).prodMk (((contDiff_const.sub h).mul contDiff_snd).add h)

/-- **Isomorphisms of bundles slide to identities.** -/
theorem IsBundleChain.slide {n : ℕ} {f : Fin (n + 1) → Map D M}
    {h : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → Fin 3 → ℝ}
    {H : Fin (n + 1) → Fin (n + 1) → (P.prod line).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hc : IsBundleChain f h H) {g : Q.Point → P.Point} (hg : IsSmooth g) {κ : Q.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, κ s ∈ Icc 0 1) :
    IsBundleChain
      (fun i => ⟨_, _, _, isFramedMap_slide (hc.isFramedMap i 0) hg hκ h₀⟩ : _ → Map (D.pull g) _)
      (fun i j => (resolution (D.pull g) (slideSet (f 0) (f i) (h i 0) g κ)).space.indicator
        fun x => h i j (slidePoint g κ x))
      fun i j => (resolution (D.pull g) (slideSet (f 0) (f i) (h i 0) g κ)).space.indicator
        fun x => H i j (slidePoint g κ x) := by
  let S (i : Fin (n + 1)) := (resolution (D.pull g) (slideSet (f 0) (f i) (h i 0) g κ)).space
  let T (i : Fin (n + 1)) := (resolution D (f i).U).space
  have hS : ∀ i, ∀ x ∈ S i, slidePoint g κ x ∈ T i := by
    rintro i ⟨y, s, t⟩ ⟨hy, ht, hU⟩
    have ht' : 0 ≤ (1 - κ s) * t := mul_nonneg (sub_nonneg.2 (h₀ s).2) ht.1
    refine ⟨hy, ⟨add_nonneg ht' (h₀ s).1, ?_⟩, fun h => ?_⟩
    · exact (add_le_add_left (mul_le_of_le_one_right (sub_nonneg.2 (h₀ s).2) ht.2) _).trans_eq
        (sub_add_cancel 1 (κ s))
    obtain ⟨h, hκs⟩ := (add_eq_zero_iff_of_nonneg ht' (h₀ s).1).1 h
    exact (hU (by simpa [hκs] using h)).1.2.2 hκs
  have hψ : ∀ i j, ∀ x ∈ S i, (S i).indicator (fun x => h i j (slidePoint g κ x)) x =
      h i j (slidePoint g κ x) := fun i j x hx => indicator_of_mem hx _
  have hF : ∀ i j, ∀ x ∈ S i, (S i).indicator (fun x => H i j (slidePoint g κ x)) x =
      H i j (slidePoint g κ x) := fun i j x hx => indicator_of_mem hx _
  have h0 : ∀ y s, slidePoint g κ (y, s, 0) = (y, g s, κ s) := fun y s => by simp [slidePoint]
  -- the slid isomorphisms carry the slid sets to each other
  have hU : ∀ i j y s, (y, g s, κ s) ∈ T i →
      ((h i j (y, g s, κ s), s) ∈ slideSet (f 0) (f j) (h j 0) g κ ↔
        (y, s) ∈ slideSet (f 0) (f i) (h i 0) g κ) := fun i j y s hx =>
    and_congr (iff_of_true ((hc.isFramedMap i j).mapsTo _ hx) hx)
      (iff_of_eq (congrArg (fun z => (z, g s) ∈ (f 0).U) (hc.trans i j 0 _ hx).1))
  have hiff : ∀ i j, ∀ x, slidePoint g κ x ∈ T i →
      ((h i j (slidePoint g κ x), x.2) ∈ S j ↔ x ∈ S i) := by
    rintro i j ⟨y, s, t⟩ hx
    refine and_congr (iff_of_true ((hc.isFramedMap i j).mapsTo _ hx).1 hx.1)
      (and_congr_right fun _ => forall_congr' ?_)
    rintro rfl
    rw [h0] at hx ⊢
    exact hU i j y s hx
  refine ⟨fun i j => ?_, fun i x hx => ?_, fun i j k x hx => ?_, fun i j x hx => ?_,
    fun i j x hx => ?_⟩
  · exact IsFramedMap.restrict
      (Map.isFramedMap_pull ⟨_, _, _, hc.isFramedMap i j⟩ (isSmooth_slidePoint hg hκ))
      (hS i) (hS j) (hiff i j)
  · rw [hψ i i x hx, hF i i x hx]
    exact hc.refl i _ (hS i x hx)
  · have hx' := (hiff i j x (hS i x hx)).2 hx
    rw [hψ i j x hx, hF i j x hx, hψ i k x hx, hF i k x hx, hψ j k _ hx', hF j k _ hx']
    exact hc.trans i j k _ (hS i x hx)
  · have hx' : (x.1, x.2, 1) ∈ S i := ⟨hx, ⟨zero_le_one, le_rfl⟩, fun h => absurd h one_ne_zero⟩
    have e : slidePoint g κ (x.1, x.2, 1) = (x.1, g x.2, 1) := by simp [slidePoint]
    rw [hψ i j _ hx', hF i j _ hx', e]
    exact hc.generic i j (x.1, g x.2) hx
  · let ψ (i : Fin (n + 1)) (y : Q.Space) := (f 0).ψ (h i 0 (y.1, g y.2, κ y.2), g y.2)
    let F (i : Fin (n + 1)) (y : Q.Space) (u : unitInterval) :=
      (f 0).frame (h i 0 (y.1, g y.2, κ y.2), g y.2) u * H i 0 (y.1, g y.2, κ y.2) u
    have hx' : (x.1, x.2, 0) ∈ S i := ⟨hx.1.1, ⟨le_rfl, zero_le_one⟩, fun _ => hx⟩
    have hj := (hU i j x.1 x.2 hx.1).2 hx
    obtain ⟨e, e'⟩ := hc.trans i j 0 _ hx.1
    rw [hψ i j _ hx', hF i j _ hx', h0]
    refine ⟨(indicator_of_mem hj (ψ j)).trans (Eq.trans ?_ (indicator_of_mem hx (ψ i)).symm),
      fun u => (congrArg (· * _) (congrFun (indicator_of_mem hj (F j)) u)).trans
        (Eq.trans ?_ (congrFun (indicator_of_mem hx (F i)) u).symm)⟩
    · exact congrArg (fun z => (f 0).ψ (z, g x.2)) e
    · rw [mul_assoc, e' u]
      exact congrArg (fun z => (f 0).frame (z, g x.2) u * H i 0 (x.1, g x.2, κ x.2) u) e

end HigherFusion.Region

end
