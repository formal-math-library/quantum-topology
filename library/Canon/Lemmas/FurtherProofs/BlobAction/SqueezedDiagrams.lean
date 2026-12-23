/-
Squeezing the blob diagrams in a region.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.MappedTuples
import Canon.Lemmas.FurtherProofs.BlobAction.RegionNormalForms
import Canon.Lemmas.FurtherProofs.BlobAction.SqueezedRegions

/-!
# Squeezing the blob diagrams in a region

Let the region `e'` arise from the region `e` by squeezing a ball.  If squeezing changes the fields
on this ball only by local relations, then `e` and `e'` have the same diagrams modulo degenerate
ones.

## Main definitions

* `FurtherProofs.BlobAction.squeezeBlobs`, `FurtherProofs.BlobAction.squeezeLabels`: the blobs
  and the labels of a squeezed diagram.

## Main results

* `FurtherProofs.BlobAction.bijective_res_regionClasses`: squeezing a ball does not change the
  diagrams modulo degenerate ones.
-/

open CategoryTheory Opposite Function PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations
open SignedTuples (entries gen)
open scoped Classical

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {e e' : Region S X} {E E' : Blob X}
  {g : E.ball.Homeo E'.ball} {Q : Finset (Blob X)} {x : S.Field X}
  {v : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- The blobs of a squeezed diagram. -/
abbrev squeezeBlobs (E E' : Blob X) : Blob X ↪ Blob X := (Equiv.swap E E').toEmbedding

/-- The labels of a squeezed diagram. -/
def squeezeLabels (g : E.ball.Homeo E'.ball) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
    ∀ b : Blob X, S.Field b.ball →₀ K :=
  update v E' ((v E).mapDomain (S.map g))

variable (h : Region.IsSqueeze e e' g)
include h

theorem mem_map_squeezeBlobs (hQ : Q ⊆ e.blobs) {t : Blob X} :
    t ∈ Q.map (squeezeBlobs E E') ↔ t = E' ∧ E ∈ Q ∨ t ∈ Q.erase E := by
  have hE' : E' ∈ Q → E' = E := fun h' => by_contra fun hne =>
    h.notMem_erase (Finset.mem_erase.2 ⟨hne, hQ h'⟩)
  rw [Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_erase]
  rcases eq_or_ne t E' with rfl | htE'
  · rw [Equiv.swap_apply_right]
    grind
  · rcases eq_or_ne t E with rfl | htE
    · rw [Equiv.swap_apply_left]
      grind
    · rw [Equiv.swap_apply_of_ne_of_ne htE htE']
      grind

theorem map_squeezeBlobs_subset (hQ : Q ⊆ e.blobs) : Q.map (squeezeBlobs E E') ⊆ e'.blobs :=
  fun t ht => by
    rw [h.blobs_eq, Finset.mem_insert]
    exact ((mem_map_squeezeBlobs h hQ).1 ht).imp And.left (Finset.erase_subset_erase E hQ ·)

theorem mapDomain_mem_relOn_squeeze (hx : S.IsChange e.blobs e.field x) {u : S.Field E.ball →₀ K}
    (hu : u ∈ U.relOn E x) : u.mapDomain (S.map g) ∈ U.relOn E' (Region.squeeze e' g x) := by
  rw [relOn, h.restrict_squeeze hx, S.bd_map, ← U.map_rel E.isBall_ball]
  exact Submodule.mem_map_of_mem hu

theorem isDiagram_squeeze (hQ : Q ⊆ e.blobs) (hx : S.IsChange e.blobs e.field x)
    (hv : U.IsDiagram C Q x v) : U.IsDiagram C (Q.map (squeezeBlobs E E')) (Region.squeeze e' g x)
      (squeezeLabels g v) := by
  have hmin {D} (hD : D ∈ Q) := Region.minimal_of_subset hQ hD
  refine ⟨⟨((h.isChange_squeeze hx).isCut (fun _ => Region.minimal) e'.isCut).mono
    (map_squeezeBlobs_subset h hQ), ?_⟩, fun t ht => ?_⟩
  · rw [Region.squeeze, bd_replace, bd_replace]
    exact hv.1.2
  rcases (mem_map_squeezeBlobs h hQ).1 ht.1 with ⟨rfl, hE⟩ | htQ
  · rw [squeezeLabels, update_self]
    exact mapDomain_mem_relOn_squeeze h hx (hv.2 E (hmin hE))
  · have hne : t ≠ E' := fun h' => h.notMem_erase (h' ▸ Finset.erase_subset_erase E hQ htQ)
    rw [squeezeLabels, update_of_ne hne, relOn, h.restrict_squeeze_of_ne hx
      (Finset.erase_subset_erase E hQ htQ)]
    exact hv.2 t (hmin (Finset.mem_of_mem_erase htQ))

/-- Squeezing is linear in the labels. -/
theorem isMultilinear_squeeze (hQ : Q ⊆ e.blobs) : U.IsMultilinear C Q fun x v =>
    if S.IsChange e.blobs e.field x then U.diagram C (Q.map (squeezeBlobs E E'))
      (Region.squeeze e' g x) (squeezeLabels g v) else 0 := by
  have hmin' {D} (hD : D ∈ Q.map (squeezeBlobs E E')) :=
    Region.minimal_of_subset (map_squeezeBlobs_subset h hQ) hD
  have hlabels (t) (ht : t ∈ Q.erase E) (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
      squeezeLabels g v t = v t := by
    have hne : t ≠ E' := fun h' => h.notMem_erase (h' ▸ Finset.erase_subset_erase E hQ ht)
    exact update_of_ne hne _ _
  have hself (v : ∀ b : Blob X, S.Field b.ball →₀ K) :
      squeezeLabels g v E' = (v E).mapDomain (S.map g) := update_self _ _ _
  have hmin {D} (hD : D ∈ Q) := Region.minimal_of_subset hQ hD
  have hmem {t} := mem_map_squeezeBlobs h hQ (t := t)
  intro x v hv
  by_cases hx : S.IsChange e.blobs e.field x
  swap
  · have hx' (t) (ht : Minimal (· ∈ Q) t) (f) : ¬S.IsChange e.blobs e.field (S.replace t f x) :=
      fun h' => hx (h'.tail ⟨h'.isCut (fun _ => Region.minimal) e.isCut, t, hQ ht.1, S.restrict t x,
        by rw [hv.1.1.replace_replace ht rfl, hv.1.1.replace_restrict_self ht]⟩)
    exact ⟨fun v' _ => by simp [hx], fun t ht => ⟨fun f => by simp [hx, hx' t ht f],
      0, fun u => (if_neg hx).symm⟩⟩
  have hv' := isDiagram_squeeze h hQ hx hv
  refine ⟨fun v' hvv' => ?_, fun t ht => ⟨fun f => ?_, ?_⟩⟩
  · simp only [hx, if_true]
    refine diagram_congr fun t ht => ?_
    rcases hmem.1 ht.1 with ⟨rfl, hE⟩ | ht
    · rw [hself, hself, hvv' E (hmin hE)]
    · rw [hlabels t ht, hlabels t ht, hvv' t (hmin (Finset.mem_of_mem_erase ht))]
  · have hxt : S.IsChange e.blobs e.field (S.replace t f x) :=
      hx.tail ⟨hx.isCut (fun _ => Region.minimal) e.isCut, t, hQ ht.1, f, rfl⟩
    simp only [hx, hxt, if_true]
    rcases eq_or_ne t E with rfl | hne
    · rw [h.squeeze_replace_self hx]
      exact diagram_replace hv' (hmin' (hmem.2 (.inl ⟨rfl, ht.1⟩))) _
    · have ht' := Finset.mem_erase.2 ⟨hne, ht.1⟩
      rw [h.squeeze_replace hx (Finset.erase_subset_erase E hQ ht')]
      exact diagram_replace hv' (hmin' (hmem.2 (.inr ht'))) _
  · simp only [hx, if_true]
    rcases eq_or_ne t E with rfl | hne
    · obtain ⟨G, hG⟩ := exists_linearMap hv' (hmin' (hmem.2 (.inl ⟨rfl, ht.1⟩)))
      refine ⟨G ∘ₗ (Finsupp.lmapDomain K K (S.map g)).restrict fun u =>
        mapDomain_mem_relOn_squeeze h hx, fun u => (hG _).trans (diagram_congr fun s hs => ?_)⟩
      rcases hmem.1 hs.1 with ⟨rfl, -⟩ | hs
      · rw [update_self, hself, update_self]
        rfl
      · rw [hlabels s hs, update_of_ne (Finset.ne_of_mem_erase hs), update_of_ne, hlabels s hs]
        exact fun h' => h.notMem_erase (h' ▸ Finset.erase_subset_erase _ hQ hs)
    · have ht' := Finset.mem_erase.2 ⟨hne, ht.1⟩
      obtain ⟨G, hG⟩ := exists_linearMap hv' (hmin' (hmem.2 (.inr ht')))
      have hr : U.relOn t x = U.relOn t (Region.squeeze e' g x) := by
        rw [relOn, relOn, h.restrict_squeeze_of_ne hx (Finset.erase_subset_erase E hQ ht')]
      refine ⟨G ∘ₗ (LinearEquiv.ofEq _ _ hr).toLinearMap, fun u =>
        (hG _).trans (diagram_congr fun s hs => ?_)⟩
      rcases hmem.1 hs.1 with ⟨rfl, -⟩ | hs
      · rw [update_of_ne, hself, hself, update_of_ne hne.symm]
        exact fun h' => h.notMem_erase (h' ▸ Finset.erase_subset_erase _ hQ ht')
      · rw [hlabels s hs]
        rcases eq_or_ne s t with rfl | hst
        · rw [update_self, update_self]
          rfl
        · rw [update_of_ne hst, update_of_ne hst, hlabels s hs]

variable (U C) in
/-- The maps that squeeze the labels of diagrams on balls. -/
theorem exists_squeezeLabel :
    ∃ s : ∀ Q : Finset (Blob X), (U.labels C).obj (op Q) →ₗ[K]
      (U.labels C).obj (op (Q.map (squeezeBlobs E E'))), ∀ Q ⊆ e.blobs, ∀ x v,
        S.IsChange e.blobs e.field x → U.IsDiagram C Q x v → s Q (config U C Q x v) =
          config U C (Q.map (squeezeBlobs E E')) (Region.squeeze e' g x) (squeezeLabels g v) := by
  have (Q : Finset (Blob X)) : ∃ f : (U.labels C).obj (op Q) →ₗ[K]
      (U.labels C).obj (op (Q.map (squeezeBlobs E E'))), Q ⊆ e.blobs → ∀ x v,
        S.IsChange e.blobs e.field x → U.IsDiagram C Q x v → f (config U C Q x v) =
          config U C (Q.map (squeezeBlobs E E')) (Region.squeeze e' g x) (squeezeLabels g v) := by
    by_cases hQ : Q ⊆ e.blobs
    · obtain ⟨f, hf⟩ := (isMultilinear_squeeze (U := U) (C := C) h hQ).exists_lift
      exact ⟨f, fun _ x v hx hv => (hf x v hv).trans (if_pos hx)⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose s hs using this
  exact ⟨s, hs⟩

variable {s : ∀ Q : Finset (Blob X), (U.labels C).obj (op Q) →ₗ[K]
    (U.labels C).obj (op (Q.map (squeezeBlobs E E')))}
  (hs : ∀ Q ⊆ e.blobs, ∀ x v, S.IsChange e.blobs e.field x → U.IsDiagram C Q x v →
    s Q (config U C Q x v) =
      config U C (Q.map (squeezeBlobs E E')) (Region.squeeze e' g x) (squeezeLabels g v))
include hs

/-- Squeezing commutes with forgetting a ball. -/
theorem squeezeLabel_res (hQ : Q ⊆ e.blobs) {P : Finset (Blob X)} {a : Blob X} (hP : P ⊆ Q)
    (hPa : P = Q.erase a) (ha : a ∈ Q) {y : (U.labels C).obj (op Q)} (hy : y ∈ labelsIn U C e Q) :
    s P (SignedTuples.res (U.labels C) hP y) =
      SignedTuples.res (U.labels C) (Finset.map_subset_map.2 hP) (s Q y) := by
  refine labelsIn_induction (N := LinearMap.eqLocus (s P ∘ₗ SignedTuples.res (U.labels C) hP)
    (SignedTuples.res (U.labels C) (Finset.map_subset_map.2 hP) ∘ₗ s Q)) (fun x v hx hv => ?_) hy
  replace hx := hx.2.2.symm e.isAntichain
  have ha' := Region.minimal_of_subset hQ ha
  have hP' (b) (hb : Minimal (· ∈ P) b) : ¬a < b := fun hab =>
    hab.ne (e.isAntichain.eq (hQ ha) (hQ (hP hb.1)) hab.le)
  have h1 (f : S.Field a.ball) : s P (config U C P (S.replace a f x) v) = config U C _
      (Region.squeeze e' g (S.replace a f x)) (squeezeLabels g v) :=
    hs P (hP.trans hQ) _ v (hx.tail ⟨hx.isCut (fun _ => Region.minimal) e.isCut, a, hQ ha, f, rfl⟩)
      (isDiagram_replace (mem_iff_of_eq_erase hPa ha) hv ha' hP' f)
  have hv' := isDiagram_squeeze h hQ hx hv
  have hmin' {D} (hD : D ∈ Q.map (squeezeBlobs E E')) :=
    Region.minimal_of_subset (map_squeezeBlobs_subset h hQ) hD
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply, hs Q hQ x v hx hv,
    res_config_sum hv hP hPa ha ha' hP', Finsupp.sum, map_sum]
  simp only [map_smul, h1]
  have hP'' {c} (hc : c ∈ Q.map (squeezeBlobs E E')) (b)
      (hb : Minimal (· ∈ P.map (squeezeBlobs E E')) b) : ¬c < b := fun hcb => hcb.ne <|
    e'.isAntichain.eq (map_squeezeBlobs_subset h hQ hc)
      (map_squeezeBlobs_subset h hQ (Finset.map_subset_map.2 hP hb.1)) hcb.le
  have hσ : P.map (squeezeBlobs E E') =
      (Q.map (squeezeBlobs E E')).erase (squeezeBlobs E E' a) := by rw [hPa, Finset.map_erase]
  rcases eq_or_ne a E with rfl | hne
  · have hE' : E' ∈ Q.map (squeezeBlobs a E') := (mem_map_squeezeBlobs h hQ).2 (.inl ⟨rfl, ha⟩)
    have hσE : squeezeBlobs a E' a = E' := Equiv.swap_apply_left a E'
    have hvE : squeezeLabels g v E' = (v a).mapDomain (S.map g) := update_self _ _ _
    rw [res_config_sum hv' _ (hσ.trans (congrArg _ hσE)) hE' (hmin' hE') (hP'' hE'), hvE]
    refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (Finsupp.sum_mapDomain_index (h :=
      fun f c => c • config U C _ (S.replace E' f (Region.squeeze e' g x)) (squeezeLabels g v))
        (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _).symm
    rw [h.squeeze_replace_self hx]
  · have haE := Finset.mem_erase.2 ⟨hne, ha⟩
    have haE' : a ∈ Q.map (squeezeBlobs E E') := (mem_map_squeezeBlobs h hQ).2 (.inr haE)
    have hne' : a ≠ E' := fun h' => h.notMem_erase (h' ▸ Finset.erase_subset_erase E hQ haE)
    have hσa : squeezeBlobs E E' a = a := Equiv.swap_apply_of_ne_of_ne hne hne'
    have hva : squeezeLabels g v a = v a := update_of_ne hne' _ _
    rw [res_config_sum hv' _ (hσ.trans (congrArg _ hσa)) haE' (hmin' haE') (hP'' haE'), hva]
    exact Finset.sum_congr rfl fun f _ => by
      rw [h.squeeze_replace hx (Finset.erase_subset_erase E hQ haE)]

/-- Squeezing degenerate labels. -/
theorem squeezeLabel_mem (hQ : Q ⊆ e.blobs) {D : Blob X} (hD : D ∈ e.blobs)
    {y : (U.labels C).obj (op Q)} (hy : y ∈ degenerateLabels U C e D Q) :
    s Q y ∈ ⨆ D : e'.blobs, degenerateLabels U C e' D (Q.map (squeezeBlobs E E')) := by
  refine degenerateLabels_induction (N := (⨆ D : e'.blobs, degenerateLabels U C e' D
    (Q.map (squeezeBlobs E E'))).comap (s Q)) (fun x v hx hv hv' => Submodule.mem_comap.2 ?_) hy
  replace hx := hx.2.2.symm e.isAntichain
  obtain ⟨hDQ, f, f', hf⟩ := hv'.resolve_left fun ⟨b, hb, b', hb', hbb', hbD, hbD'⟩ =>
    hbb' ((e.isAntichain.eq (hQ hb) hD hbD).trans (e.isAntichain.eq (hQ hb') hD hbD').symm)
  rw [hs Q hQ x v hx hv]
  have hin := Region.isInside_of_isChange (h.isChange_squeeze hx) (map_squeezeBlobs_subset h hQ)
  rcases eq_or_ne D E with rfl | hne
  · refine config_mem_iSup h.mem' hin (.inr ⟨(mem_map_squeezeBlobs h hQ).2 (.inl ⟨rfl, hDQ⟩),
      S.map g f, S.map g f', (update_self _ _ _).trans ?_⟩)
    rw [hf, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  · have hDE := Finset.mem_erase.2 ⟨hne, hDQ⟩
    have hDe := Finset.erase_subset_erase E hQ hDE
    have hne' : D ≠ E' := fun h' => h.notMem_erase (h' ▸ hDe)
    exact config_mem_iSup (h.erase_subset hDe) hin (.inr
      ⟨(mem_map_squeezeBlobs h hQ).2 (.inr hDE), f, f', (update_of_ne hne' _ _).trans hf⟩)

/-- Squeezing degenerate diagrams. -/
theorem mapTuples_mem_degenerateChains {m : ℕ} {y : SignedTuples.Chains (U.labels C) m}
    (hy : y ∈ generated (SignedTuples.boundary (U.labels C)) (chainsIn fun Q =>
      ⨆ D : e.blobs, outermost e.blobs (degenerateLabels U C e D) Q) m) :
    mapTuples (squeezeBlobs E E') s m y ∈ degenerateChains U C e' m := by
  have h1 (m : ℕ) : chainsIn (fun Q => ⨆ D : e.blobs, outermost e.blobs
      (degenerateLabels U C e D) Q) m ≤ (chainsIn (fun Q => ⨆ D : e'.blobs,
        degenerateLabels U C e' D Q) m).comap (mapTuples (squeezeBlobs E E') s m) := by
    refine chainsIn_le fun B x hx => ?_
    rw [Submodule.mem_comap, mapTuples_gen, SignedTuples.res_refl]
    refine gen_mem_chainsIn_of_eq (entries_trans _ B) ?_
    refine iSup_le (a := (⨆ D : e'.blobs, degenerateLabels U C e' D _).comap (s (entries B)))
      (fun D x hx => ?_) hx
    rcases mem_outermost_iff.1 hx with rfl | ⟨hB, hx⟩
    exacts [zero_mem _, squeezeLabel_mem h hs hB D.2 hx]
  have h2 (m : ℕ) : chainsIn (fun Q => ⨆ D : e.blobs, outermost e.blobs
      (degenerateLabels U C e D) Q) (m + 1) ≤ LinearMap.eqLocus
        (SignedTuples.boundary (U.labels C) m ∘ₗ mapTuples (squeezeBlobs E E') s (m + 1))
        (mapTuples (squeezeBlobs E E') s m ∘ₗ SignedTuples.boundary (U.labels C) m) := by
    refine chainsIn_le fun B x hx => ?_
    refine iSup_le (a := (LinearMap.eqLocus (SignedTuples.boundary (U.labels C) m ∘ₗ
      mapTuples (squeezeBlobs E E') s (m + 1)) (mapTuples (squeezeBlobs E E') s m ∘ₗ
        SignedTuples.boundary (U.labels C) m)).comap (gen (U.labels C) B le_rfl))
      (fun D x hx => boundary_mapTuples B x fun i => ?_) hx
    rcases mem_outermost_iff.1 hx with rfl | ⟨hB, hx⟩
    · simp only [map_zero]
    · exact squeezeLabel_res h hs hB _ (entries_forget B i) (Finset.mem_map_of_mem B
        (Finset.mem_univ i)) ((isCollapse e).degenerate_le D.2 hx)
  obtain ⟨y₁, hy₁, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
  have h3 := h2 m hz
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.comp_apply] at h3
  rw [map_add, ← h3]
  exact add_mem (mem_generated (h1 m hy₁)) (d_mem_generated (h1 (m + 1) hz))

omit h hs in
theorem res_config_of_eq {P : Finset (Blob X)} (hPQ : P = Q) :
    SignedTuples.res (U.labels C) hPQ.le (config U C Q x v) = config U C P x v := by
  subst hPQ
  exact SignedTuples.res_refl _ _ _

/-- Each diagram on balls of the region `e'` is squeezed. -/
theorem exists_mapTuples_eq {m : ℕ} {y : SignedTuples.Chains (U.labels C) m}
    (hy : y ∈ chainsIn (outermost e'.blobs (labelsIn U C e')) m) :
    ∃ z ∈ chainsIn (outermost e.blobs (labelsIn U C e)) m,
      mapTuples (squeezeBlobs E E') s m z = y := by
  refine chainsIn_le (N := (chainsIn (outermost e.blobs (labelsIn U C e)) m).map
    (mapTuples (squeezeBlobs E E') s m)) (fun B y hy => ?_) hy
  rcases mem_outermost_iff.1 hy with rfl | ⟨hB, hy⟩
  · rw [map_zero]
    exact zero_mem _
  refine labelsIn_induction (N := ((chainsIn (outermost e.blobs (labelsIn U C e)) m).map
    (mapTuples (squeezeBlobs E E') s m)).comap (gen (U.labels C) B le_rfl))
      (fun x' v' hx' hv' => ?_) hy
  obtain ⟨x, hx, rfl⟩ := h.exists_squeeze_eq (hx'.2.2.symm e'.isAntichain)
  have hσ (b : Blob X) : squeezeBlobs E E' (squeezeBlobs E E' b) = b := Equiv.swap_apply_self _ _ b
  have hBB : (B.trans (squeezeBlobs E E')).trans (squeezeBlobs E E') = B :=
    DFunLike.ext _ _ fun i => hσ (B i)
  have hσb {b : Blob X} (hb : b ∈ e.blobs.erase E) : squeezeBlobs E E' b = b :=
    Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase hb) fun h' => h.notMem_erase (h' ▸ hb)
  have hB' {b : Blob X} (hb : b ∈ entries B) : b = E' ∨ b ∈ e.blobs.erase E :=
    Finset.mem_insert.1 (h.blobs_eq ▸ hB hb)
  have hmem {b : Blob X} : b ∈ entries (B.trans (squeezeBlobs E E')) ↔
      squeezeBlobs E E' b ∈ entries B := by
    rw [entries_trans, Finset.mem_map_equiv, Equiv.symm_swap]
    rfl
  have hQ : entries (B.trans (squeezeBlobs E E')) ⊆ e.blobs := fun b hb => by
    rcases hB' (hmem.1 hb) with hb | hb
    · have h1 : squeezeBlobs E E' E' = E := Equiv.swap_apply_right E E'
      rw [← hσ b, hb, h1]
      exact h.mem
    · rw [← hσ b, hσb hb]
      exact Finset.mem_of_mem_erase hb
  obtain ⟨v, hv, hvv'⟩ : ∃ v, U.IsDiagram C (entries (B.trans (squeezeBlobs E E'))) x v ∧
      ∀ t ∈ entries B, squeezeLabels g v t = v' t := by
    have hmin {D} (hD : D ∈ entries B) := Region.minimal_of_subset hB hD
    obtain ⟨u, hu⟩ : ∃ u : S.Field E.ball →₀ K, E' ∈ entries B →
        u ∈ U.relOn E x ∧ u.mapDomain (S.map g) = v' E' := by
      by_cases hE' : E' ∈ entries B
      · have h1 := hv'.2 E' (hmin hE')
        rw [relOn, h.restrict_squeeze hx, S.bd_map, ← U.map_rel E.isBall_ball] at h1
        obtain ⟨u, hu, hu'⟩ := h1
        exact ⟨u, fun _ => ⟨hu, hu'⟩⟩
      · exact ⟨0, fun h => absurd h hE'⟩
    refine ⟨update v' E u, ⟨⟨(hx.isCut (fun _ => Region.minimal) e.isCut).mono hQ, ?_⟩,
      fun t ht => ?_⟩, fun t ht => ?_⟩
    · have h1 := hv'.1.2
      rwa [Region.squeeze, bd_replace, bd_replace] at h1
    · rcases eq_or_ne t E with rfl | hne
      · rw [update_self]
        exact (hu (Equiv.swap_apply_left t E' ▸ hmem.1 ht.1)).1
      · have ht' := Finset.mem_erase.2 ⟨hne, hQ ht.1⟩
        rw [update_of_ne hne, relOn, ← h.restrict_squeeze_of_ne hx ht']
        exact hv'.2 t (hmin (hσb ht' ▸ hmem.1 ht.1))
    · rcases hB' ht with rfl | ht'
      · rw [squeezeLabels, update_self, update_self, (hu ht).2]
      · have hne : t ≠ E' := fun h' => h.notMem_erase (h' ▸ ht')
        rw [squeezeLabels, update_of_ne hne, update_of_ne (Finset.ne_of_mem_erase ht')]
  refine ⟨gen (U.labels C) (B.trans (squeezeBlobs E E')) le_rfl (config U C _ x v),
    gen_mem_chainsIn _ ((SignedTuples.res_refl (U.labels C) _ _).symm ▸ mem_outermost_iff.2 (.inr
      ⟨hQ, config_mem_labelsIn (Region.isInside_of_isChange hx hQ) v⟩)), ?_⟩
  have e1 : entries B = (entries (B.trans (squeezeBlobs E E'))).map (squeezeBlobs E E') := by
    rw [← entries_trans, hBB]
  rw [mapTuples_gen, SignedTuples.res_refl, hs _ hQ x v hx hv, SignedTuples.gen_congr _ hBB _ e1.le,
    ← SignedTuples.gen_res _ B le_rfl e1.le, res_config_of_eq e1,
    config_congr fun t ht => hvv' t ht.1]

/-- Squeezing diagrams on balls gives diagrams in the squeezed region. -/
theorem mapTuples_mem_chainsIn {m : ℕ} {y : SignedTuples.Chains (U.labels C) m}
    (hy : y ∈ chainsIn (outermost e.blobs (labelsIn U C e)) m) :
    mapTuples (squeezeBlobs E E') s m y ∈ chainsIn (labelsIn U C e') m := by
  refine chainsIn_le (N := (chainsIn (labelsIn U C e') m).comap
    (mapTuples (squeezeBlobs E E') s m)) (fun B y hy => ?_) hy
  rcases mem_outermost_iff.1 hy with rfl | ⟨hB, hy⟩
  · rw [map_zero]
    exact zero_mem _
  refine labelsIn_induction (N := ((chainsIn (labelsIn U C e') m).comap
    (mapTuples (squeezeBlobs E E') s m)).comap (gen (U.labels C) B le_rfl)) (fun x v hx hv => ?_) hy
  replace hx := hx.2.2.symm e.isAntichain
  rw [Submodule.mem_comap, Submodule.mem_comap, mapTuples_gen, SignedTuples.res_refl,
    hs _ hB x v hx hv]
  exact gen_mem_chainsIn_of_eq (entries_trans _ B) (config_mem_labelsIn
    (Region.isInside_of_isChange (h.isChange_squeeze hx) (map_squeezeBlobs_subset h hB)) _)

section

omit hs

variable (hU : ∀ f, S.bd f = S.bd (S.restrict E e.field) →
  fieldSetoid U E f (S.restrict E (S.replace E' (S.map g f) e'.field)))
include hU

/-- A diagram and the squeezed diagram agree modulo degenerate ones. -/
theorem gen_sub_squeeze_mem {m : ℕ} {B : Fin m ↪ Blob X} (hB : entries B ⊆ e.blobs)
    (hx : S.IsChange e.blobs e.field x) (hv : U.IsDiagram C (entries B) x v) :
    gen (U.labels C) B le_rfl (config U C (entries B) x v - config U C (entries B)
      (Region.squeeze e' g x) (update v E ((v E).mapDomain fun f =>
        S.restrict E (S.replace E' (S.map g f) e'.field)))) ∈ degenerateChains U C e m := by
  have hx' := h.isChange_squeeze hx
  let φ : ∀ D : Blob X, S.Field D.ball → S.Field D.ball :=
    update (fun _ f => f) E fun f => S.restrict E (S.replace E' (S.map g f) e'.field)
  have hφE : φ E = fun f => S.restrict E (S.replace E' (S.map g f) e'.field) := update_self _ _ _
  have hφ {D} (hD : D ≠ E) : φ D = id := update_of_ne hD _ _
  have h1 := gen_sub_mem (U := U) (C := C) (φ := φ) hB (Region.isInside_of_isChange hx hB)
    ((Region.isInside_of_isChange hx' (Finset.empty_subset _)).trans h.le |>.2.2.symm e.isAntichain
      |> (Region.isInside_of_isChange · hB)) hv (fun D hD f hf => ?_) fun D hD => ?_
  · convert h1 using 4
    funext D
    rcases eq_or_ne D E with rfl | hne
    · rw [update_self, hφE]
    · rw [update_of_ne hne, hφ hne, Finsupp.mapDomain_id]
  · rcases eq_or_ne D E with rfl | hne
    · rw [hφE]
      exact hU f hf
    · rw [hφ hne]
      exact (fieldSetoid U D).refl f
  · rcases eq_or_ne D E with rfl | hne
    · have hw : S.bd (S.restrict E' e'.field) = S.bd (S.map g (S.restrict D x)) := by
        rw [S.bd_map, ← h.bd_eq, hx.bd_restrict (fun _ => Region.minimal) hD e.isCut]
      rw [hφE]
      dsimp only
      rw [← h.restrict_replace hx' hw, ← h.restrict_squeeze hx, (hx'.isCut (fun _ => Region.minimal)
        e'.isCut).replace_restrict_self (Region.minimal h.mem')]
    · rw [hφ hne]
      exact h.restrict_squeeze_of_ne hx (Finset.mem_erase.2 ⟨hne, hD⟩)

include hs in
/-- Squeezing does not change a diagram that contains the ball `E`, modulo degenerate ones. -/
theorem gen_addFirst_sub_mem (hne : E' ≠ E) {m : ℕ} {B : Fin m ↪ Blob X} (hE : E ∉ entries B)
    (hB : entries (addFirst B hE) ⊆ e.blobs) (hx : S.IsChange e.blobs e.field x)
    (hv : U.IsDiagram C (entries (addFirst B hE)) x v) :
    gen (U.labels C) (addFirst B hE) le_rfl (config U C _ x v) - mapTuples (squeezeBlobs E E') s
      (m + 1) (gen (U.labels C) (addFirst B hE) le_rfl (config U C _ x v)) ∈
        degenerateChains U C e (m + 1) := by
  have hx' := h.isChange_squeeze hx
  have hlt : E' < E := lt_of_le_of_ne h.le_ball hne
  have hmin : Minimal (· ∈ entries (addFirst B hE)) E := Region.minimal_of_subset hB (by
    rw [entries_addFirst]
    exact Finset.mem_insert_self _ _)
  have hBe : entries B ⊆ e.blobs.erase E := fun b hb => Finset.mem_erase.2
    ⟨ne_of_mem_of_not_mem hb hE, hB (by
      rw [entries_addFirst]
      exact Finset.mem_insert_of_mem hb)⟩
  have hE' : E' ∉ entries B := fun h' => h.notMem_erase (hBe h')
  -- the tuples `(E, B)`, `(E', B)` and `(E', E, B)`
  have e₁ : entries (addFirst B hE) = insert E (entries B) := entries_addFirst B hE
  have e₂ : (entries (addFirst B hE)).map (squeezeBlobs E E') = insert E' (entries B) := by
    ext t
    rw [mem_map_squeezeBlobs h hB, e₁, Finset.erase_insert hE, Finset.mem_insert]
    simp
  have e₃ : (addFirst B hE).trans (squeezeBlobs E E') = addFirst B hE' := by
    have h1 : squeezeBlobs E E' E = E' := Equiv.swap_apply_left E E'
    have h2 (i : Fin m) : squeezeBlobs E E' (B i) = B i :=
      have hi : B i ∈ entries B := Finset.mem_map_of_mem B (Finset.mem_univ i)
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi hE) (ne_of_mem_of_not_mem hi hE')
    refine DFunLike.ext _ _ fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    exacts [h1, h2 i]
  have hQ : insert E' (entries B) ⊆ e'.blobs := e₂ ▸ map_squeezeBlobs_subset h hB
  have hin := ((Region.isInside_of_isChange hx' hQ).trans h.le).insert_ball h.mem
  have hEQ : E ∉ insert E' (entries B) := fun h' => (Finset.mem_insert.1 h').elim hne.symm hE
  have hEmin : ¬Minimal (· ∈ insert E (insert E' (entries B))) E := fun h' => hlt.not_ge
    (h'.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hlt.le)
  have hvz : U.IsDiagram C (insert E (insert E' (entries B))) (Region.squeeze e' g x)
      (squeezeLabels g v) := isDiagram_insert_of_not_minimal (e₂ ▸ isDiagram_squeeze h hB hx hv)
    (hin.2.1.mono Finset.subset_union_left) hEmin
  have h₁ : entries (addFirst B hE) ⊆ insert E (insert E' (entries B)) := by
    rw [e₁]
    exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
  have h₂ : entries (addFirst B hE') ⊆ insert E' (entries B) := (entries_addFirst B hE').le
  have h₃ := Finset.subset_insert E (insert E' (entries B))
  have h1 := gen_sub_gen_mem h.mem hlt hE hE' (by rw [e₁, Finset.insert_comm]) h₁ (h₂.trans h₃)
    (config_mem_labelsIn (U := U) (C := C) hin (squeezeLabels g v))
  have r₁ := res_config_glue hvz h₁ (a := E') (by
    rw [e₁, Finset.insert_comm, Finset.erase_insert]
    exact fun h' => (Finset.mem_insert.1 h').elim hne hE')
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) fun _ => ⟨E, hmin, hlt⟩
  have r₂ := res_config_of_not_minimal hvz h₃ (Finset.erase_insert hEQ).symm
    (Finset.mem_insert_self _ _) hEmin
  have h2 : mapTuples (squeezeBlobs E E') s (m + 1) (gen (U.labels C) (addFirst B hE) le_rfl
      (config U C _ x v)) = gen (U.labels C) (addFirst B hE') h₂ (config U C _
        (Region.squeeze e' g x) (squeezeLabels g v)) := by
    rw [mapTuples_gen, SignedTuples.res_refl, hs _ hB x v hx hv, SignedTuples.gen_congr _ e₃ _
      (h₂.trans e₂.ge), ← SignedTuples.gen_res _ _ h₂ e₂.ge, res_config_of_eq e₂.symm]
  have h3 := gen_sub_squeeze_mem h hU hB hx hv
  rw [← SignedTuples.gen_res _ _ le_rfl h₁, ← SignedTuples.gen_res _ _ h₂ h₃, r₁, r₂,
    config_congr (v' := update v E ((v E).mapDomain fun f =>
      S.restrict E (S.replace E' (S.map g f) e'.field)))] at h1
  · have h4 := add_mem h3 h1
    rwa [map_sub, sub_add_sub_cancel, ← h2] at h4
  intro t ht
  rcases eq_or_ne t E with rfl | htE
  · rw [gluedLabels, if_pos hlt, update_self, squeezeLabels, update_self, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun f hf => h.restrict_replace hx' ?_
    rw [S.bd_map, U.bd_eq_of_mem (hv.2 _ hmin) f hf, ← h.bd_eq,
      hx.bd_restrict (fun _ => Region.minimal) h.mem e.isCut]
  · have ht' : t ∈ e.blobs.erase E := Finset.mem_erase.2 ⟨htE, hB ht.1⟩
    rw [update_of_ne htE, gluedLabels, if_neg, squeezeLabels, update_of_ne]
    · exact fun h' => h.notMem_erase (h' ▸ ht')
    · exact fun h' => h.notMem_erase
        (e'.isAntichain.eq h.mem' (h.erase_subset ht') h'.le ▸ ht')

include hs in
/-- Squeezing does not change diagrams on balls modulo degenerate ones. -/
theorem mapTuples_sub_mem (hne : E' ≠ E) {m : ℕ} {y : SignedTuples.Chains (U.labels C) m}
    (hy : y ∈ chainsIn (outermost e.blobs (labelsIn U C e)) m) :
    y - mapTuples (squeezeBlobs E E') s m y ∈ degenerateChains U C e m := by
  have key {m : ℕ} {B : Fin m ↪ Blob X} (hE : E ∉ entries B) :
      ∀ y ∈ outermost e.blobs (labelsIn U C e) (entries B), gen (U.labels C) B le_rfl y ∈
        (degenerateChains U C e m).comap (LinearMap.id - mapTuples (squeezeBlobs E E') s m) := by
    intro y hy
    rcases mem_outermost_iff.1 hy with rfl | ⟨hB, hy⟩
    · rw [map_zero]
      exact zero_mem _
    refine labelsIn_induction (N := ((degenerateChains U C e m).comap (LinearMap.id -
      mapTuples (squeezeBlobs E E') s m)).comap (gen (U.labels C) B le_rfl))
        (fun x v hx hv => ?_) hy
    replace hx := hx.2.2.symm e.isAntichain
    have hBE {b : Blob X} (hb : b ∈ entries B) : b ≠ E ∧ b ≠ E' :=
      ⟨ne_of_mem_of_not_mem hb hE, fun h' => h.notMem_erase
        (h' ▸ Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hb hE, hB hb⟩)⟩
    have e₁ : B.trans (squeezeBlobs E E') = B := DFunLike.ext _ _ fun i =>
      have hi := hBE (Finset.mem_map_of_mem B (Finset.mem_univ i))
      Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
    have e₂ : entries B = (entries B).map (squeezeBlobs E E') := by rw [← entries_trans, e₁]
    have h1 := gen_sub_squeeze_mem h hU hB hx hv
    rw [config_congr (v := update v E _) (v' := squeezeLabels g v) fun t ht => by
      rw [update_of_ne (hBE ht.1).1, squeezeLabels, update_of_ne (hBE ht.1).2]] at h1
    rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
      mapTuples_gen, SignedTuples.res_refl, hs _ hB x v hx hv, SignedTuples.gen_congr _ e₁ _ e₂.le,
      ← SignedTuples.gen_res _ B le_rfl e₂.le, res_config_of_eq e₂, ← map_sub]
    exact h1
  suffices chainsIn (outermost e.blobs (labelsIn U C e)) m ≤ (degenerateChains U C e m).comap
    (LinearMap.id - mapTuples (squeezeBlobs E E') s m) from this hy
  obtain _ | m := m
  · exact chainsIn_le fun B y hy => key (by simp) y hy
  refine chainsIn_le_of_addFirst E (fun B hE => key hE) fun B hE y hy => ?_
  rcases mem_outermost_iff.1 hy with rfl | ⟨hB, hy⟩
  · rw [map_zero]
    exact zero_mem _
  have e₁ := entries_addFirst B hE
  refine labelsIn_induction (N := ((degenerateChains U C e (m + 1)).comap (LinearMap.id -
    mapTuples (squeezeBlobs E E') s (m + 1))).comap (gen (U.labels C) (addFirst B hE) e₁.le))
      (fun x v hx hv => ?_) hy
  have h1 := gen_addFirst_sub_mem h hs hU hne hE (e₁ ▸ hB) (hx.2.2.symm e.isAntichain) (e₁ ▸ hv)
  rwa [← res_config_of_eq e₁, SignedTuples.gen_res] at h1

end

omit h hs in
/-- **Squeezing a ball of a region** does not change the diagrams modulo degenerate ones. -/
theorem bijective_res_regionClasses (h : e' ≤ e) (hE : E ∈ e.blobs) (hE' : E' ≤ E)
    (hb : e'.blobs = insert E' (e.blobs.erase E)) (g : E.ball.Homeo E'.ball)
    (hg : S.map g.boundary (S.bd (S.restrict E e.field)) = S.bd (S.restrict E' e'.field))
    (hU : ∀ f, S.bd f = S.bd (S.restrict E e.field) →
      fieldSetoid U E f (S.restrict E (S.replace E' (S.map g f) e'.field))) (m : ℕ) :
    Bijective ((regionClasses U C).res m (WithTop.coe_le_coe.2 h)) := by
  have h' : Region.IsSqueeze e e' g := ⟨h, hE, hE', hb, hg⟩
  rcases eq_or_ne E' E with rfl | hne
  · have hb' : e'.blobs = e.blobs := by rw [hb, Finset.insert_erase hE]
    have h2 : (e : WithTop (Region S X)) ≤ e' :=
      WithTop.coe_le_coe.2 (Region.isInside_of_isChange (hb' ▸ h.2.2) hb'.ge)
    exact bijective_iff_has_inverse.2 ⟨(regionClasses U C).res m h2, fun x =>
      ((regionClasses U C).res_res ..).trans ((regionClasses U C).res_self ..), fun x =>
        ((regionClasses U C).res_res ..).trans ((regionClasses U C).res_self ..)⟩
  obtain ⟨s, hs⟩ := exists_squeezeLabel U C h'
  have hle (r : Region S X) {y} (hy : y ∈ chainsIn (labelsIn U C r) m) :
      ∃ z ∈ chainsIn (outermost r.blobs (labelsIn U C r)) m, y - z ∈ degenerateChains U C r m := by
    obtain ⟨d, hd, z, hz, rfl⟩ := Submodule.mem_sup.1 (chainsIn_labelsIn_le m hy)
    exact ⟨z, hz, (add_sub_cancel_right d z).symm ▸ hd⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : y ∈ degenerateChains U C e m := (Submodule.Quotient.mk_eq_zero
      ((degenerateChains U C e m).submoduleOf (chainsIn (labelsBelow U C e) m))).1 hy
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change y ∈ degenerateChains U C e' m
    obtain ⟨z, hz, hyz⟩ := hle e' hy'
    obtain ⟨w, hw, rfl⟩ := exists_mapTuples_eq h' hs hz
    have h2 := mapTuples_sub_mem h' hs hU hne hw
    have h3 := degenerateChains_mono U C (WithTop.coe_le_coe.2 h) m hyz
    have h4 : w ∈ degenerateChains U C e m := by
      have := add_mem h2 (sub_mem h1 h3)
      simpa using this
    have h5 := mapTuples_mem_degenerateChains h' hs ((isCollapse e).mem_generated_outermost hw h4)
    simpa using add_mem hyz h5
  · obtain ⟨⟨y, hy'⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨z, hz, hyz⟩ := hle e hy'
    refine ⟨Submodule.mkQ _ ⟨_, mapTuples_mem_chainsIn h' hs hz⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change mapTuples (squeezeBlobs E E') s m z - y ∈ degenerateChains U C e m
    have h2 := neg_mem (add_mem hyz (mapTuples_sub_mem h' hs hU hne hz))
    simpa using h2

end FurtherProofs.BlobAction
