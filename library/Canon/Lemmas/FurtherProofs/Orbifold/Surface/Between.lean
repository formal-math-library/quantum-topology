/-
Surfaces between two links, as bordisms and as maps of homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Slab
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Surfaces between two links

A surface between two links, which is given as a set, is a bordism between their closed
three-orbifolds.  It has a map of homology, which is unique up to the sign.

## Main definitions

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsBetween K K' D a b X`: the bordism `X` is the surface
  `D` between the times `a` and `b`.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap K K' D a b m`: the map of homology.

## Main results

* `FurtherProofs.Orbifold.Ground.LinkSlice.exists_isMap`: surfaces have maps.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_eq_of_diffeomorph`: isotopic surfaces.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_eq_of_time`: changes of the time.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_isEmbedded_of_isTotal`: other equations.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_eq_smul`: products.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType
open SingularCube (IsSurface)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {G : Ground Y}

namespace Ground.LinkSlice

section

variable {𝒮 : Type*} [SliceType 𝒮] {K K' : G.LinkSlice 𝒮} {O : Set Y} {D D' : Set (ℝ × Y)}
  {a b : ℝ} {X X' : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice}

/-- The bordism `X` is the surface `D` between the link `K` at the time `a` and the link `K'` at the
time `b`.  It is cut where the surface stands still. -/
def IsBetween (K K' : G.LinkSlice 𝒮) (D : Set (ℝ × Y)) (a b : ℝ)
    (X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice) : Prop :=
  a < b ∧ ∃ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), G.IsTrack E a b K.link K'.link ∧
    E.IsJoined (a - 1) (b + 1) ∧ (∀ p, p.1 ∈ Icc a b → (p ∈ E.zeros ↔ p ∈ D)) ∧
      X.IsSurface G (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y))
        (fun _ => K.neck E (a - 1) one_half_pos) fun _ => K'.neck E (b + 1) one_half_pos

/-- **Surfaces between two links** are bordisms. -/
theorem exists_isBetween (h𝒮 : indexStep 𝒮 ∣ 4) (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    (hD : IsSurface O G.link.zeros D a b K.link.zeros K'.link.zeros) :
    ∃ X, K.IsBetween K' D a b X := by
  obtain ⟨E, hE, hED⟩ := exists_isTrack hO hGO hD rfl rfl K.subset_agreeSet K'.subset_agreeSet
  have hJ := hE.isJoined hD hED
  have hab := hD.lt
  obtain ⟨X, hX⟩ := LinkSlice.exists_isSurface (K := K) (K' := K') h𝒮 hE.region (by linarith)
    (fun p hp => hE.early ⟨show p.1 ≤ a by linarith [hp.1.2], trivial⟩)
    (fun p hp => hE.late ⟨show b ≤ p.1 by linarith [hp.1.1], trivial⟩) hJ
  exact ⟨X, hab, E, hE, hJ, hED, hX⟩

/-- **Isotopic surfaces** give isomorphic bordisms. -/
theorem IsBetween.exists_isIsomorphism (hX : K.IsBetween K' D a b X)
    (hX' : K.IsBetween K' D' a b X') (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    (j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y))
    (hj : ∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ O → j p = p)
    (hjD : ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D')) : ∃ i V, X.IsIsomorphism X' i V := by
  obtain ⟨hab, E, hE, -, hED, hX⟩ := hX
  obtain ⟨-, E', hE', -, hED', hX'⟩ := hX'
  have h1 {p : ℝ × Y} : (j p).1 ∈ Ioo a b ↔ p.1 ∈ Ioo a b := by
    constructor <;> intro h <;> by_contra h'
    · rw [hj p (.inl h')] at h
      exact h' h
    · have h2 := j.injective (hj (j p) (.inl h'))
      exact h' (h2.symm ▸ h)
  have h2 {p : ℝ × Y} (hp : p.1 ∈ Icc a b) : (j p).1 ∈ Icc a b := by
    by_cases h : p.1 ∈ Ioo a b
    · exact Ioo_subset_Icc_self (h1.2 h)
    · rwa [hj p (.inl h)]
  have h3 {p : ℝ × Y} (hp : p.1 ∉ Icc a b) : j p = p :=
    hj p (.inl fun h => hp (Ioo_subset_Icc_self h))
  have h4 : j ⁻¹' (Ioo (a - 1) (b + 1) ×ˢ univ) = Ioo (a - 1) (b + 1) ×ˢ univ := ext fun p => by
    by_cases h : p.1 ∈ Ioo a b
    · have h5 := h1.2 h
      exact iff_of_true ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, trivial⟩
        ⟨⟨by linarith [h.1], by linarith [h.2]⟩, trivial⟩
    · rw [mem_preimage, hj p (.inl h)]
  refine hX.exists_isIsomorphism_of_zeros hX' j.isLocalDiffeomorph j.injective (fun p => ?_)
    ((congrArg (j '' ·) h4).symm.trans (image_preimage_eq _ j.surjective)) (fun p hp => ?_)
    (a := a - 1 / 4) (b := b + 1 / 4) (θ := id) (by linarith) (by linarith)
    contDiff_id (fun t => by rw [deriv_id]; exact one_pos) (fun p hp => ?_) (fun _ _ => rfl)
    fun _ _ => rfl
  · by_cases h : p.1 ∈ Icc a b
    · rw [hED p h, hjD p h, hED' _ (h2 h)]
    · rw [h3 h]
      rcases lt_or_ge p.1 a with h5 | h5
      · have h6 : p ∈ (Iic a ×ˢ univ : Set (ℝ × Y)) := ⟨h5.le, trivial⟩
        rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.early h6),
          ConeStructure.mem_zeros_iff_of_mem_stillSet (hE'.early h6)]
      · have h6 : p ∈ (Ici b ×ˢ univ : Set (ℝ × Y)) :=
          ⟨le_of_not_ge fun h6 => h ⟨h5, h6⟩, trivial⟩
        rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.late h6),
          ConeStructure.mem_zeros_iff_of_mem_stillSet (hE'.late h6)]
  · rwa [← j.injective (hj (j p) (.inr (hGO (subset_closure (G.core_subset hp)))))]
  · have h5 : ∀ᶠ q in 𝓝 p, j q = q := by
      rcases hp with hp | hp | hp
      · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
        refine h3 fun h => ?_
        have h5 : q.1 < a - 1 / 4 := hq
        linarith [h.1]
      · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
        refine h3 fun h => ?_
        have h5 : b + 1 / 4 < q.1 := hq
        linarith [h.2]
      · filter_upwards [(hO.preimage continuous_snd).mem_nhds (hGO (subset_closure hp))] with q hq
          using hj q (.inr hq)
    refine ⟨h5, ?_⟩
    rw [h5.self_of_nhds]
    rcases hp with hp | hp | hp
    · have h6 : p ∈ (Iic a ×ˢ univ : Set (ℝ × Y)) := ⟨show p.1 ≤ a by linarith, trivial⟩
      exact ⟨K.link, hE.early h6, hE'.early h6⟩
    · have h6 : p ∈ (Ici b ×ˢ univ : Set (ℝ × Y)) := ⟨show b ≤ p.1 by linarith, trivial⟩
      exact ⟨K'.link, hE.late h6, hE'.late h6⟩
    · have h6 : p ∈ (univ ×ˢ closure G.region : Set (ℝ × Y)) := ⟨trivial, subset_closure hp⟩
      exact ⟨G.link, hE.region h6, hE'.region h6⟩

end

variable {K K' : G.LinkSlice FloerSlice} {O : Set Y} {D D' : Set (ℝ × Y)} {a b : ℝ}
  {m m' : K.slice.homology →+ K'.slice.homology}

/-- The map `m` or `-m` is that of the surface `D` between the link `K` at the time `a` and the link
`K'` at the time `b`. -/
def IsMap (K K' : G.LinkSlice FloerSlice) (D : Set (ℝ × Y)) (a b : ℝ)
    (m : K.slice.homology →+ K'.slice.homology) : Prop :=
  ∃ X, K.IsBetween K' D a b X ∧ X.IsMap m

/-- **Surfaces between two links** have maps. -/
theorem exists_isMap (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    (hD : IsSurface O G.link.zeros D a b K.link.zeros K'.link.zeros) : ∃ m, K.IsMap K' D a b m := by
  obtain ⟨X, hX⟩ := exists_isBetween dvd_rfl hO hGO hD
  exact X.exists_isMap.imp fun m hm => ⟨X, hX, hm⟩

/-- **Isotopic surfaces** have the same map, up to the sign. -/
theorem IsMap.exists_eq_of_diffeomorph (h : K.IsMap K' D a b m) (h' : K.IsMap K' D' a b m')
    (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    (j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y))
    (hj : ∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ O → j p = p)
    (hjD : ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D')) : ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  obtain ⟨X, hX, hm⟩ := h
  obtain ⟨X', hX', hm'⟩ := h'
  obtain ⟨i, V, hi⟩ := hX.exists_isIsomorphism hX' hO hGO j hj hjD
  exact (hi.exists_eq_smul hm hm').imp fun s hs x => DFunLike.congr_fun hs x

/-- A change of the time which is a translation before and after an interval. -/
private theorem exists_time_translation {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t)
    (hab : a < b) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t ≤ a - 1 / 2, θ t = τ a + (t - a)) ∧ (∀ t ∈ Icc a b, θ t = τ t) ∧
        ∀ t ≥ b + 1 / 2, θ t = τ b + (t - b) := by
  have h1 (s r : ℝ) : ContDiff ℝ ∞ fun t : ℝ => r + (t - s) := by fun_prop
  have h2 (s r t : ℝ) : 0 < deriv (fun t : ℝ => r + (t - s)) t := by
    rw [deriv_const_add, deriv_sub_const_fun, deriv_id'']
    exact one_pos
  obtain ⟨f, hf, hf', hfa, hfb⟩ := RibbonGraphB.exists_smooth_increasing_glue (h1 a (τ a)) hτ
    (h2 a (τ a)) hτ' (show a - 1 / 2 < a by linarith) (by linarith)
  obtain ⟨θ, hθ, hθ', h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue hf (h1 b (τ b)) hf'
    (h2 b (τ b)) (show b < b + 1 / 2 by linarith) (by rw [hfb b hab.le]; linarith)
  exact ⟨θ, hθ, hθ', fun t ht => (h3 t (by linarith)).trans (hfa t ht),
    fun t ht => (h3 t ht.2).trans (hfb t ht.1), h4⟩

/-- **Changes of the time.** -/
theorem IsMap.exists_eq_of_time {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t)
    (h : K.IsMap K' D a b m) (h' : K.IsMap K' D' (τ a) (τ b) m')
    (hD : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ D ↔ (τ t, y) ∈ D') : ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  obtain ⟨X, ⟨hab, E, hE, hJ, hED, hX⟩, hm⟩ := h
  obtain ⟨X', ⟨hab', E', hE', -, hED', hX'⟩, hm'⟩ := h'
  obtain ⟨θ, hθ, hθ', h1, h2, h3⟩ := exists_time_translation hτ hτ' hab
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have ha : θ a = τ a := h2 a ⟨le_rfl, hab.le⟩
  have hb : θ b = τ b := h2 b ⟨hab.le, le_rfl⟩
  have h4 {p : ℝ × Y} (hp : p.1 < a) : (θ p.1, p.2) ∈ K.link.stillSet E' :=
    hE'.early ⟨(ha ▸ hθm hp).le, trivial⟩
  have h5 {p : ℝ × Y} (hp : b < p.1) : (θ p.1, p.2) ∈ K'.link.stillSet E' :=
    hE'.late ⟨(hb ▸ hθm hp).le, trivial⟩
  obtain ⟨X₀, hX₀, i, V, hi⟩ := hE.exists_isIsomorphism (t := τ a - 1) (t' := τ b + 1) dvd_rfl hJ
    hE'.region hX hθ hθ' (by linarith)
    (fun r hr => by rw [h1 r (by linarith [(abs_le.1 hr).2])]; ring)
    (fun r hr => by rw [h3 r (by linarith [(abs_le.1 hr).1])]; ring) (fun p => by
      rcases lt_or_ge p.1 a with hp | hp
      · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (h4 hp),
          ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.early ⟨hp.le, trivial⟩)]
      rcases lt_or_ge b p.1 with hp' | hp'
      · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (h5 hp'),
          ConeStructure.mem_zeros_iff_of_mem_stillSet (hE.late ⟨hp'.le, trivial⟩)]
      have h6 := hD p.1 ⟨hp, hp'⟩ p.2
      rwa [← hED _ ⟨hp, hp'⟩, ← h2 _ ⟨hp, hp'⟩, ← hED' _ ⟨ha ▸ hθm.monotone hp,
        hb ▸ hθm.monotone hp'⟩] at h6) (fun _ => h4) fun _ => h5
  obtain ⟨i', V', hi'⟩ := hX₀.exists_isIsomorphism_of_eq hX'
  exact (hi'.exists_eq_smul (hi.isMap_iff.1 hm) hm').imp fun s hs x => DFunLike.congr_fun hs x

/-- **Other equations of the surface.**  The map is that of a part of each four-orbifold over a
surface with the same points, if its bundle is that of the link before and after. -/
theorem IsMap.exists_isEmbedded_of_isTotal {m : K.slice.homology →+ K.slice.homology}
    (h : K.IsMap K D a b m) {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hE : univ ×ˢ closure G.region ⊆ G.link.stillSet E)
    (hED : ∀ p, p.1 ∈ Icc a b → (p ∈ E.zeros ↔ p ∈ D))
    (hKE : ∀ p, p.1 < a ∨ b < p.1 → p ∈ K.link.stillSet E)
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4}
    {F : QuaternionBundle T} (hF : G.IsTotal F)
    (hKF : ∀ p : ℝ × K.slice.Space, p.1 < a ∨ b < p.1 →
      K.slice.frame.cylinder.AgreesAt T (Prod.map id K.point) p ∧
        K.slice.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id K.point) p) :
    ∃ (X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K.slice)
      (c : OpenPartialHomeomorph X.Space (ConeManifold E)),
      X.IsEmbedded F (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y))
        (fun _ => earlyEnd (K.neck E (a - 1) one_half_pos))
        (fun _ => lateEnd (K.neck E (b + 1) one_half_pos)) c ∧ X.IsMap m := by
  obtain ⟨X, ⟨hab, E₀, hE₀, hJ, hE₀D, hX⟩, hm⟩ := h
  obtain ⟨X₀, hX₀, i, V, hi⟩ := hE₀.exists_isIsomorphism (t := a - 1) (t' := b + 1) dvd_rfl hJ hE
    hX contDiff_id (fun t => by rw [deriv_id]; exact one_pos) (by linarith)
    (fun r _ => (add_sub_cancel _ _).symm) (fun r _ => (add_sub_cancel _ _).symm) (fun p => by
      show p ∈ E₀.zeros ↔ p ∈ E.zeros
      rcases lt_or_ge p.1 a with hp | hp
      · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hKE _ (.inl hp))]
        exact ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₀.early ⟨hp.le, trivial⟩)
      rcases lt_or_ge b p.1 with hp' | hp'
      · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hKE _ (.inr hp'))]
        exact ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₀.late ⟨hp'.le, trivial⟩)
      exact (hE₀D p ⟨hp, hp'⟩).trans (hED p ⟨hp, hp'⟩).symm) (fun p hp => hKE _ (.inl hp))
      fun p hp => hKE _ (.inr hp)
  have h1 (s : ℝ) (hs : s + 1 / 2 ≤ a ∨ b ≤ s - 1 / 2) :
      F.IsTiltedNeck K.slice.datum.bundle (K.neck E s one_half_pos) :=
    QuaternionBundle.isTiltedNeck_of_agreesAt (h := .const Y s) contMDiff_const one_half_pos
      (K.isGraphNeck_neck E s one_half_pos) fun p (hp : |p.1 - s| < 1 / 2) => hKF p
        (hs.imp (fun hs => by linarith [(abs_lt.1 hp).2]) fun hs => by linarith [(abs_lt.1 hp).1])
  obtain ⟨X₁, c, hc, i', V', hi'⟩ := hX₀.exists_isEmbedded_of_isTotal dvd_rfl
    ((nonempty_Ioo.2 (by linarith)).prod univ_nonempty) hF (fun _ => h1 _ (.inl (by linarith)))
    fun _ => h1 _ (.inr (by linarith))
  exact ⟨X₁, c, hc, hi'.isMap_iff.1 (hi.isMap_iff.1 hm)⟩

omit [ConnectedSpace Y] in
/-- Surfaces have bundles which are those of a link where the surface is the link. -/
theorem exists_isTotal (K : G.LinkSlice FloerSlice)
    {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    (hE : univ ×ˢ closure G.region ⊆ G.link.stillSet E) {A : Set (ℝ × Y)} (hA : IsClosed A)
    (hKE : A ⊆ K.link.stillSet E) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4)
      (F : QuaternionBundle T), G.IsTotal F ∧ ∀ p : ℝ × K.slice.Space, (p.1, K.point p.2) ∈ A →
        K.slice.frame.cylinder.AgreesAt T (Prod.map id K.point) p ∧
          K.slice.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id K.point) p := by
  obtain ⟨S, B, hB, hKB⟩ := K.isSlice
  obtain ⟨T, F, hF, hT⟩ := exists_isTotal_agreesAt hE (κ := Unit) (fun _ => hB) (A := fun _ => A)
    (fun _ => hA) (fun _ => hKE) Subsingleton.pairwise
  exact ⟨T, F, hF, fun p hp =>
    ⟨MetricFrame.AgreesAt.comp (T' := S.cylinder) (a := Prod.map id K.point) (hT () _ hp)
      ((hKB p.2).1.prodMap p.1),
    MetricBundle.AgreesAt.comp (F' := B.cylinder.toMetricBundle) (a := Prod.map id K.point)
      (hB.agreesAt_cylinder hF (hT () _ hp)) ((hKB p.2).2.prodMap p.1)⟩⟩

omit [ConnectedSpace Y] in
/-- A surface which stands still at all times. -/
private theorem exists_isStill (K : G.LinkSlice FloerSlice) :
    ∃ E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y), univ ×ˢ closure G.region ⊆ G.link.stillSet E ∧
      K.link.stillSet E = univ := by
  refine ⟨K.link.comap contMDiff_snd surjective_mfderiv_snd, fun p hp => ?_,
    (ConeStructure.stillSet_eq surjective_mfderiv_snd).trans ConeStructure.agreeSet_self⟩
  obtain ⟨k, l, hk, hl, h⟩ := K.subset_agreeSet hp.2
  exact ⟨k, l, hk, hl, h.comp (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd⟩

/-- **Products** have the identity. -/
theorem IsMap.exists_eq_smul {m : K.slice.homology →+ K.slice.homology} (h : K.IsMap K D a b m)
    (hD : ∀ t ∈ Icc a b, ∀ y, (t, y) ∈ D ↔ y ∈ K.link.zeros) : ∃ s : ℤˣ, ∀ x, m x = s • x := by
  have hab := h.choose_spec.1.1
  obtain ⟨E, hE, hKE⟩ := exists_isStill K
  obtain ⟨T, F, hF, h1⟩ := K.exists_isTotal hE isClosed_univ hKE.ge
  obtain ⟨X, c, hc, hm⟩ := h.exists_isEmbedded_of_isTotal hE (fun p hp =>
    (ConeStructure.mem_zeros_iff_of_mem_stillSet (hKE.ge trivial)).trans (hD p.1 hp p.2).symm)
    (fun _ _ => hKE.ge trivial) hF fun p _ => h1 p trivial
  obtain ⟨Z, hZ⟩ := K.slice.exists_isCylinder
  let φ : OpenPartialHomeomorph (ℝ × K.slice.Space) (ConeManifold E) :=
    ((Homeomorph.refl ℝ).prodCongr K.point).toOpenPartialHomeomorph
  have h3 : φ '' {p | a - 1 < p.1 ∧ p.1 < b + 1} = (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y)) := by
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨hq, trivial⟩,
      fun hp => ⟨(p.1, K.point.symm p.2), hp.1, Prod.ext rfl (K.point.apply_symm_apply p.2)⟩⟩
  obtain ⟨l, hl⟩ := hZ.exists_isIsomorphism_of_isEmbedded (φ := φ) (h := .const _ (a - 1))
    (h' := .const _ (b + 1)) (hε := one_half_pos) (hε' := one_half_pos)
    ((congrArg (fun U => X.IsEmbedded F U _ _ c) h3).mpr hc) (.of_forall fun p _ =>
      (h1 p trivial).2) (subset_univ _) contMDiff_const contMDiff_const
    (fun _ => show a - 1 < b + 1 by linarith) (fun _ _ => rfl) fun _ _ => rfl
  exact (hl.exists_eq_smul hZ.isMap hm).imp fun s hs x => DFunLike.congr_fun hs x

end Ground.LinkSlice

end FurtherProofs.Orbifold
