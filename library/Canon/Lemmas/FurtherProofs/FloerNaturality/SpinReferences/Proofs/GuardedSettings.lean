/-
Families of circles on one surface with a guard for the pairing.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.IsReference
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SideGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.WoundFilter

/-!
# Guarded settings

Some families of circles in general position are related to a lower family `a₀` and some others to
an upper family `b₀`.  They are guarded when their periodic domains are, for the pairing with a
function `χ` of maps from the surface to the circle.  Families that are wound often join them.

## Main definitions

* `FurtherProofs.FloerNaturality.AreGuarded`: families with guarded periodic domains.
* `FurtherProofs.FloerNaturality.IsGuardedSetting`: the guarded families.

## Main results

* `FurtherProofs.FloerNaturality.IsGuardedSetting.comp`: some of the families.
* `FurtherProofs.FloerNaturality.AreGuarded.eventually_snoc`,
  `FurtherProofs.FloerNaturality.IsGuardedSetting.eventually_snoc`: one more family.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {N n : ℕ} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k}
  {a₀ b₀ : CircleFamily E} {f : Flavour} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}

variable (χ m) in
/-- The periodic domains of the families `c` with indices in `T` or `T'` are guarded for the pairing
with `χ`, those in `T` being the lower ones. -/
def AreGuarded (f : Flavour) (c : Fin N → CircleFamily E) (T T' : Set (Fin N)) : Prop :=
  ∃ F : Fin N → CutFamily E.Surface (Fin E.d), (∀ a, (F a).union = circleSet (c a)) ∧
    IsGuarded F (E.w m) (sidePairing χ F T) ((-1 : ℤ) ∈ f.levels) (T ∪ T') (⋃ a, (F a).union)ᶜ

/-- Some of the families are guarded. -/
theorem AreGuarded.comp (h : AreGuarded χ m f c T T') (hd : Disjoint T T') {e : Fin n → Fin N}
    (he : Injective e) {T₁ T₁' : Set (Fin n)} (hT : ∀ a ∈ T₁, e a ∈ T) (hT' : ∀ a ∈ T₁', e a ∈ T') :
    AreGuarded χ m f (c ∘ e) T₁ T₁' := by
  obtain ⟨F, hF, hg⟩ := h
  exact ⟨F ∘ e, fun a => hF (e a), (hg.comp hd he hT hT').mono subset_rfl
    (compl_subset_compl.2 (iUnion_subset fun a => subset_iUnion (fun a => (F a).union) (e a)))⟩

/-- A guard for the flavour with negative levels is one for every flavour. -/
theorem AreGuarded.of_minus (h : AreGuarded χ m .minus c T T') : AreGuarded χ m f c T T' := by
  obtain ⟨F, hF, hg⟩ := h
  exact ⟨F, hF, fun q hq hU k hk _ hle => hg q hq hU k hk
    (.inl (show (-1 : ℤ) < 0 by norm_num)) hle⟩

variable (χ m a₀ b₀) in
/-- The families `c` are in general position, those in `T` are related to `a₀` and those in `T'` to
`b₀`, and their periodic domains are guarded for the pairing with `χ`. -/
structure IsGuardedSetting (f : Flavour) (c : Fin N → CircleFamily E) (T T' : Set (Fin N)) :
    Prop where
  /-- The families are in general position. -/
  areFamilies : AreFamilies E c
  /-- No family is on both sides. -/
  disjoint : Disjoint T T'
  /-- The lower circles. -/
  lower : ∀ a ∈ T, AreEquivalentFamilies (E.w m) a₀ (c a)
  /-- The upper circles. -/
  upper : ∀ b ∈ T', AreEquivalentFamilies (E.w m) b₀ (c b)
  /-- The periodic domains are guarded. -/
  isGuarded : AreGuarded χ m f c T T'

/-- Some of the families. -/
theorem IsGuardedSetting.comp (h : IsGuardedSetting χ m a₀ b₀ f c T T') {e : Fin n → Fin N}
    (he : Injective e) (hn : 2 ≤ n) {T₁ T₁' : Set (Fin n)} (hT : ∀ a ∈ T₁, e a ∈ T)
    (hT' : ∀ a ∈ T₁', e a ∈ T') : IsGuardedSetting χ m a₀ b₀ f (c ∘ e) T₁ T₁' where
  areFamilies := h.areFamilies.comp he hn
  disjoint := disjoint_left.2 fun a ha ha' => disjoint_left.1 h.disjoint (hT a ha) (hT' a ha')
  lower a ha := h.lower _ (hT a ha)
  upper a ha := h.upper _ (hT' a ha)
  isGuarded := h.isGuarded.comp h.disjoint he hT hT'

/-- Settings for the flavour with negative levels are settings for every flavour. -/
theorem IsGuardedSetting.of_minus (h : IsGuardedSetting χ m a₀ b₀ .minus c T T') :
    IsGuardedSetting χ m a₀ b₀ f c T T' where
  areFamilies := h.areFamilies
  disjoint := h.disjoint
  lower := h.lower
  upper := h.upper
  isGuarded := h.isGuarded.of_minus

/-- **The lower circles alone** are guarded for every flavour. -/
theorem IsGuardedSetting.lower_only (hχ : ∀ g, χ (realClass g) = 0) {f' : Flavour}
    (h : IsGuardedSetting χ m a₀ b₀ f c T T') : IsGuardedSetting χ m a₀ b₀ f' c T ∅ where
  areFamilies := h.areFamilies
  disjoint := disjoint_empty T
  lower := h.lower
  upper _ h := h.elim
  isGuarded := by
    obtain ⟨F, hF, hg⟩ := h.isGuarded
    refine ⟨F, hF, fun q hq hU k hk _ hle => hg q hq (fun a ha => hU a fun h => ha (.inl
      (h.resolve_right (notMem_empty a)))) k hk (.inr ?_) hle⟩
    have e : T.indicator q.1 = q.1 := indicator_eq_self.2 fun a ha => by_contra fun hT =>
      ha (hU a fun h => hT (h.resolve_right (notMem_empty a)))
    have h0 : (2 : ℝ) * k = 0 := by
      rw [hk]
      show -χ (cutClass F (T.indicator q.1)) = 0
      rw [e, ← (mem_cutLifts.1 hq).1, hχ, neg_zero]
    exact_mod_cast (mul_eq_zero.1 h0).resolve_left two_ne_zero

/-- Two crossing families are in general position. -/
theorem areFamilies_pair {a b : CircleFamily E} (ha : IsDiagramFamily E a)
    (hb : IsDiagramFamily E b) (h : CurveFamily.Crosses a b) : AreFamilies E ![a, b] where
  two_le := le_rfl
  isDiagramFamily := Fin.forall_fin_two.2 ⟨ha, hb⟩
  crosses i j hij := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, MOV.crosses_symm h, absurd rfl hij]
  no_triple i j l hij hjl hil := by omega

/-- A family that crosses the given ones and misses their crossings joins them. -/
theorem AreFamilies.snoc (hk : E.k = 1) (h : AreFamilies E c) {b : CircleFamily E}
    (hb : MOV.IsSystem {E.w m} b)
    (hcr : ∀ i, CurveFamily.Crosses (c i) b)
    (hX : ∀ i j, i ≠ j → Disjoint (circleSet (c i) ∩ circleSet (c j)) (circleSet b)) :
    AreFamilies E (Fin.snoc c b : Fin (N + 1) → CircleFamily E) := by
  have hb' := (isDiagramFamily_iff_isSystem hk).2 ((range_w_eq_singleton hk E.w m).symm ▸ hb)
  let M := h.multi.addFamily (c := b) ⟨hb'.isSmoothEmbedding, hb'.disjoint, hb'.w_notMem,
    hb'.component, hcr, fun i j hij => (hX i j hij).inter_eq⟩
  exact ⟨M.two_le, fun i => ⟨M.curve_isSmoothEmbedding i, M.curve_disjoint i,
    fun m => M.w_notMem m i, M.component i⟩, M.transverse, fun _ _ _ => circleSet_inter_eq_empty M⟩

/-- **Finitely many points off a further family** meet every region of the given ones. -/
theorem AreFamilies.exists_finite_meets (h : AreFamilies E c) {β : CircleFamily E}
    (hβ : MOV.IsSystem {E.w m} β) : ∃ Z : Set E.Surface, Z.Finite ∧ E.w m ∈ Z ∧
      Disjoint Z (circleSet β) ∧ Disjoint Z (⋃ a, circleSet (c a)) ∧
      ∀ x ∉ ⋃ a, circleSet (c a), ∃ z ∈ Z, z ∈ connectedComponentIn (⋃ a, circleSet (c a))ᶜ x := by
  have hlc : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  have hGu : G.union = circleSet β := iUnion_congr hG
  obtain ⟨B, hB, -, hBoff, hmeet⟩ := Diag.exists_finite_meets_compl
    h.multi.exists_preconnected_cover finite_empty disjoint_bot_left
  set C : Set E.Surface := ⋃ a, circleSet (c a)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((h.multi.isCurveFamily_curve i).continuous k)).isClosed
  have hex : ∀ z : B, ∃ y ∈ connectedComponentIn Cᶜ z.1, y ∉ circleSet β := fun z => by
    obtain ⟨y, hy, hyG⟩ := G.dense_compl_union.inter_open_nonempty _
      hC.isOpen_compl.connectedComponentIn
      ⟨z.1, mem_connectedComponentIn (disjoint_left.1 hBoff z.2)⟩
    exact ⟨y, hy, hGu ▸ hyG⟩
  choose y hy hyβ using hex
  have : Finite B := hB
  refine ⟨insert (E.w m) (range y), (finite_range y).insert _, mem_insert _ _, ?_, ?_,
    fun x hx => ?_⟩
  · rw [disjoint_insert_left]
    exact ⟨fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hβ.disjoint_avoid i) hi rfl, disjoint_left.2 <| by
        rintro _ ⟨z, rfl⟩
        exact hyβ z⟩
  · rw [disjoint_insert_left]
    exact ⟨fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (h.isDiagramFamily i).w_notMem m hi, disjoint_left.2 <| by
        rintro _ ⟨z, rfl⟩
        exact connectedComponentIn_subset _ _ (hy z)⟩
  · obtain ⟨z, hz, hzx⟩ := hmeet x hx
    exact ⟨y ⟨z, hz⟩, mem_insert_of_mem _ ⟨⟨z, hz⟩, rfl⟩,
      (connectedComponentIn_eq hzx).symm.subset (hy ⟨z, hz⟩)⟩

/-- **Wound families join** guarded ones, on either side. -/
theorem AreGuarded.eventually_snoc (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (h : AreFamilies E c) (hg : AreGuarded χ m f c T T') {β : CircleFamily E}
    (hβ : MOV.IsSystem {E.w m} β) (F₀ : CutFamily E.Surface (Fin E.d)) {T₁ T₁' : Set (Fin (N + 1))}
    (hd : Disjoint T₁ T₁') (hT : ∀ a : Fin N, a.castSucc ∈ T₁ ↔ a ∈ T)
    (hT' : ∀ a : Fin N, a.castSucc ∈ T₁' ↔ a ∈ T') :
    ∀ᶠ b in woundFamilies F₀ (E.w m) β,
      AreFamilies E (Fin.snoc c b : Fin (N + 1) → CircleFamily E) ∧
        AreEquivalentFamilies (E.w m) β b ∧
        AreGuarded χ m f (Fin.snoc c b : Fin (N + 1) → CircleFamily E) T₁ T₁' := by
  obtain ⟨F, hF, hg⟩ := hg
  have hU : ⋃ a, (F a).union = ⋃ a, circleSet (c a) := iUnion_congr hF
  obtain ⟨Z, hZ, hwZ, hZβ, hZc, hmeet⟩ := h.exists_finite_meets hβ
  let ε : Fin (N + 1) ≃ Option (Fin N) := finSuccEquivLast
  have hV : ∀ a, some a ∈ ε '' T₁ ↔ a ∈ T := fun a => by
    rw [← hT, ← ε.injective.mem_set_image, finSuccEquivLast_castSucc]
  have hV' : ∀ a, some a ∈ ε '' T₁' ↔ a ∈ T' := fun a => by
    rw [← hT', ← ε.injective.mem_set_image, finSuccEquivLast_castSucc]
  obtain ⟨C, hC⟩ := (hg.of_meets (Z := Z) (by rw [hU]; exact hmeet)).exists_forall_sidePairing hZ
    hwZ hχ F₀ hV hV'
  have hsys : ∀ i, MOV.IsSystem {E.w m} (c i) := fun i => range_w_eq_singleton hk E.w m ▸
    (isDiagramFamily_iff_isSystem hk).1 (h.isDiagramFamily i)
  have hX : (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), circleSet (c i) ∩ circleSet (c j)).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij => finite_curves_inter
      (h.multi.isCurveFamily_curve i) (h.multi.isCurveFamily_curve j) (h.crosses i j hij)
  filter_upwards [eventually_isWound (F := F₀) (finite_range c) (forall_mem_range.2 hsys)
    (hX.union hZ) hZ hZβ C] with b hb
  obtain ⟨F₁, Q, k, hk', hF₁, hfol, hQb, hQ, hpath⟩ := hb.exists_paths
  rw [biUnion_range] at hQ hpath
  have hdis := disjoint_union_left.1 hb.disjoint
  refine ⟨h.snoc hk hb.isSystem (fun i => hb.crosses _ (mem_range_self i))
    fun i j hij => hdis.1.mono_left fun x hx => ?_, .single (.inl hb.isotopy), joinCuts F F₁ ∘ ε,
    fun a => ?_, ?_⟩
  · simp only [mem_iUnion]
    exact ⟨i, j, hij, hx⟩
  · cases a using Fin.lastCases with
    | last => simpa [ε] using hF₁
    | cast a => simpa [ε] using hF a
  · refine ((hC F₁ _ Q k hk' hfol (fun a => ?_) hpath).comp (disjoint_image_of_injective ε.injective
      hd) ε.injective (fun a ha => mem_image_of_mem ε ha) fun a ha => mem_image_of_mem ε ha).mono
      subset_rfl ?_
    · rw [hF a]
      exact disjoint_compl_left.mono_right (subset_iUnion (fun a => circleSet (c a)) a)
    · refine subset_compl_iff_disjoint_right.2 (disjoint_iUnion_right.2 fun a => ?_)
      cases a using Fin.lastCases with
      | last =>
        have e : ((joinCuts F F₁ ∘ ε) (Fin.last N)).union = circleSet b := by simpa [ε] using hF₁
        rw [e]
        exact disjoint_union_left.2 ⟨hdis.2, hQb⟩
      | cast a =>
        have e : ((joinCuts F F₁ ∘ ε) a.castSucc).union = circleSet (c a) := by
          simpa [ε] using hF a
        rw [e]
        exact disjoint_union_left.2 ⟨hZc.mono_right (subset_iUnion (fun a => circleSet (c a)) a),
          (subset_compl_iff_disjoint_right.1 hQ).mono_right
            (subset_iUnion (fun a => circleSet (c a)) a)⟩

/-- **Wound families join** on the side of the given family. -/
theorem IsGuardedSetting.eventually_snoc (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (h : IsGuardedSetting χ m a₀ b₀ f c T T') {β : CircleFamily E} (hβ : MOV.IsSystem {E.w m} β)
    (F₀ : CutFamily E.Surface (Fin E.d)) {T₁ T₁' : Set (Fin (N + 1))} (hd : Disjoint T₁ T₁')
    (hT : ∀ a : Fin N, a.castSucc ∈ T₁ ↔ a ∈ T) (hT' : ∀ a : Fin N, a.castSucc ∈ T₁' ↔ a ∈ T')
    (hl : Fin.last N ∈ T₁ → β = a₀) (hl' : Fin.last N ∈ T₁' → β = b₀) :
    ∀ᶠ b in woundFamilies F₀ (E.w m) β,
      IsGuardedSetting χ m a₀ b₀ f (Fin.snoc c b : Fin (N + 1) → CircleFamily E) T₁ T₁' := by
  filter_upwards [h.isGuarded.eventually_snoc hk hχ h.areFamilies hβ F₀ hd hT hT']
    with b ⟨hb, hβb, hg⟩
  refine ⟨hb, hd, fun a ha => ?_, fun a ha => ?_, hg⟩
  · cases a using Fin.lastCases with
    | last => simpa using hl ha ▸ hβb
    | cast a => simpa using h.lower a ((hT a).1 ha)
  · cases a using Fin.lastCases with
    | last => simpa using hl' ha ▸ hβb
    | cast a => simpa using h.upper a ((hT' a).1 ha)

end FurtherProofs.FloerNaturality
