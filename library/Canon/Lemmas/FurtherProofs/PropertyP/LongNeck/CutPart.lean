/-
Parts of a half which is cut out of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ComplementNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap

/-!
# Parts of a half which is cut out

A half is cut out of a twisted space, and a part of it with the same neck is put in its place.  The
new space is a part of the old one.

## Main results

* `FurtherProofs.PropertyP.Place.IsMove.of_isImage`: motions in parts of a piece.
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_isPart_right`: the new space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y} (hf : Piece.IsPart f)
include hf

/-- Surfaces in a part of a piece can be moved to each other in the part if their regions lie in it
and they can be moved to each other in the piece. -/
theorem IsMove.of_isImage {p p' : Place X} {r r' : Place Y} (hp : p.IsImage f r)
    (hp' : p'.IsImage f r') (h : r.IsMove r') : p.IsMove p' := by
  obtain ⟨U, h, u, hU, hUg, ⟨hUr, hUz⟩, hh, hu, hg, h01, hc⟩ := h
  have hfU (x) (hx : f x ∈ U) : x ∈ p.region ∧ x ∈ p'.region := by
    obtain ⟨h1, h2⟩ := hUr hx
    rw [hp.region_eq, hf.injective.mem_set_image] at h1
    rw [hp'.region_eq, hf.injective.mem_set_image] at h2
    exact ⟨h1, h2⟩
  refine ⟨f ⁻¹' U, fun z => h (z.1, f z.2), fun x => u (f x), hU.preimage hf.contMDiff.continuous,
    fun g x hx => ?_, ⟨hfU, ?_⟩, ?_, hu.comp hf.contMDiff.contMDiffOn subset_rfl, fun g x hx => ?_,
    fun x hx => ?_, ?_⟩
  · rw [mem_preimage, hf.map_smul]
    exact hUg g _ hx
  · rw [← image_subset_iff, image_union, ← hp.zeros_eq, ← hp'.zeros_eq]
    exact hUz
  · exact hh.comp (contMDiff_fst.prodMk (hf.contMDiff.comp contMDiff_snd)).contMDiffOn
      fun z hz => ⟨trivial, hz.2⟩
  · simp only [hf.map_smul]
    exact hg g _ hx
  · obtain ⟨h1, h2, h3⟩ := h01 _ hx
    exact ⟨h1.trans (hp.apply_eq x (hfU x hx).1), h2,
      h3.trans (congrArg (u (f x) * ·) (hp'.apply_eq x (hfU x hx).2))⟩
  · refine ((Topology.IsInducing.id.prodMap hf.isOpenEmbedding.isInducing).isCompact_preimage_iff
      fun z hz => ?_).2 hc
    obtain ⟨x, -, hx⟩ := hp.region_eq.subset (hUr hz.2.1).1
    exact ⟨(z.1, x), Prod.ext rfl hx⟩

/-- Lists of places in a part of a piece are the same up to the regions if their images are. -/
theorem forall₂_isMove_of_isImage {a b : List (Place X)} {a' b' : List (Place Y)}
    (ha : List.Forall₂ (IsImage f) a a') (hb : List.Forall₂ (IsImage f) b b')
    (h : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') a' b') :
    List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') a b := by
  induction ha generalizing b b' with
  | nil =>
    obtain rfl := List.forall₂_nil_left_iff.1 h
    obtain rfl := List.forall₂_nil_right_iff.1 hb
    exact .nil
  | @cons p r a a' hp _ ih =>
    obtain ⟨r', b', hr, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
    obtain ⟨p', b, hp', hb', rfl⟩ := List.forall₂_cons_right_iff.1 hb
    refine .cons ⟨hf.injective.image_injective ?_, hr.2.of_isImage hf hp hp'⟩ (ih hb' h')
    rw [← hp.zeros_eq, ← hp'.zeros_eq, hr.1]

end Place

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X Y : TwistedSpace}
  {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece}
  {i : OpenPartialHomeomorph L.toPiece Y} {k : OpenPartialHomeomorph R'.toPiece Y} {T : ℝ}

/-- **A part of the half which is cut out** is put in its place: the new space is a part of the old
one. -/
theorem TwistedHalf.IsComplement.exists_isPart_right [Nonempty N] (hL : L.IsComplement l φ)
    (hφ : Piece.IsPart φ) (h : L.IsUnion R' Y i k T) {g : R'.toPiece → R.toPiece}
    (hg : Piece.IsPart g)
    (hgt : ∀ x, R.neckTime (g x) = R'.neckTime x)
    (hgn : ∀ t y, 0 < t → g (R'.neck (t, y)) = R.neck (t, y))
    (hgm : ∀ x, ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • M).det ≠ 0) ∧
      ∀ m, mfderiv (𝓡 4) (𝓡 4) g x (R'.toPiece.frame m x) = ∑ l, M m l • R.toPiece.frame l (g x))
    (hgc : ∀ x, R.complexField (g x) = R'.complexField x) {n : Counting} (hn : IsInvariant n)
    (hX : X.IsConnected) (hY : Y.IsConnected)
    (hc : ∀ (X' : TwistedSpace) i' k', L.IsUnion R X' i' k' T → X'.IsConnected →
      ∃ ε : ℤˣ, ∀ (b : List (Place L.toPiece)) b₁ b₂, (∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) →
        List.Forall₂ (Place.IsImage (Y := X'.toPiece) i') b b₁ →
        List.Forall₂ (Place.IsImage (Y := Y.toPiece) i) b b₂ → IsSeparated b₁ →
        n Y b₂ = ε * n X' b₁) :
    ∃ ψ : Y.toPiece → X.toPiece, Piece.IsPart ψ ∧
      Piece.CarriesField ψ Y.complexField X.complexField ∧ range ψ = (φ '' (range g)ᶜ)ᶜ ∧
      (∀ x, R'.neckTime x < 1 / 2 → ψ (k x) = φ (g x)) ∧ (∀ x, l x ∉ range φ → ψ (i x) = l x) ∧
      ∃ ε : ℤˣ, ∀ (a : List (Place Y.toPiece)) a', IsSeparated a →
        List.Forall₂ (Place.IsImage ψ) a a' → (∀ p ∈ a', Disjoint p.zeros (closure (range φ))) →
        n Y a = ε * n X a' := by
  have hT := h.one_le
  obtain ⟨X', F, i', k', h', ⟨hF, hFs, hFc, K, hK, hFK⟩, hFi, hFk⟩ := hL.exists_isUnion T hT
  obtain ⟨ψ, hψ, hψc, hψi, hψk⟩ := h'.exists_isPart_right h hg hgt hgn hgm hgc
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  have hk' (x) (hx : R.neckTime x < 2 * T) : x ∈ k'.source := hσ'.right.mem_source_iff.2 hx
  have hk (x) (hx : R'.neckTime x < 1 / 2) : F (ψ (k x)) = φ (g x) := by
    rw [hψk x (by linarith)]
    exact hFk _ (by rwa [hgt])
  refine ⟨F ∘ ψ, hF.comp hψ, hFc.comp hψc hF hψ, ?_, hk, fun x hx => ?_, ?_⟩
  · have hg0 (w) (hw : w ∉ range g) : R.neckTime w ≤ 0 := by
      by_contra! h0
      obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq w h0
      exact hw ⟨_, (hgn _ y h0).trans hy⟩
    have hφk (w) (hw : w ∉ range g) : F (k' w) = φ w := hFk w ((hg0 w hw).trans_lt (by norm_num))
    ext x
    constructor
    · rintro ⟨y, rfl⟩ ⟨w, hw, hwy⟩
      have h1 : k' w = ψ y := hF.injective ((hφk w hw).trans hwy)
      rcases h.exists_eq_or y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [hψi x hx] at h1
        obtain ⟨t, ht, y, -, rfl⟩ :=
          h'.exists_neck_eq hx ((hg0 w hw).trans_lt (by linarith)) h1.symm
        exact hw ⟨_, hgn _ y (by linarith [ht.2])⟩
      · rw [hψk x hx] at h1
        exact hw ⟨x, k'.injOn (hk' _ (by rwa [hgt])) (hk' w ((hg0 w hw).trans_lt (by linarith)))
          h1.symm⟩
    · intro hx
      obtain ⟨z, rfl⟩ := hFs x
      rcases h'.exists_eq_or z with ⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩
      · exact ⟨i y, congrArg F (hψi y hy)⟩
      · by_cases h1 : w ∈ range g
        · obtain ⟨w, rfl⟩ := h1
          exact ⟨k w, congrArg F (hψk w (by rwa [← hgt]))⟩
        · exact absurd ⟨w, h1, (hφk w h1).symm⟩ hx
  · exact (congrArg F (hψi x (by rw [hL.neckTime_eq x hx]; linarith))).trans (hFi x hx)
  obtain ⟨ε, hε⟩ := hc X' i' k' h' ((hF.isConnected_iff hFs).2 hX)
  obtain ⟨ε', hε'⟩ := hn.part ((hF.isConnected_iff hFs).2 hX) hF hFs ⟨K, hK, fun x hx =>
    ⟨1, one_mem _, fun i => (hFK x hx i).trans (by simp [Matrix.one_apply]; rfl)⟩⟩
  refine ⟨ε * ε', fun a a' ha haa had => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hlc (x) (hx : l x ∉ closure (range φ)) : L.neckTime x = -1 :=
    hL.neckTime_eq x fun h1 => hx (subset_closure h1)
  have hi : Piece.IsPartOn (X := L.toPiece) (Y := Y.toPiece) i {x | l x ∉ closure (range φ)} := by
    refine (IsLongNeck.isPartOn (L := L.toPiece) (X := Y.toPiece) hσ le_rfl).mono
      (isClosed_closure.isOpen_compl.preimage hL.isPart.contMDiff.continuous)
      (fun g x hx h1 => hx ?_) fun x hx => ?_
    · have h2 := map_mem_closure (t := range φ) (X.toPiece.isTwist.contMDiff_smul g⁻¹).continuous
        h1 ?_
      · rwa [hL.isPart.map_smul, inv_smul_smul] at h2
      · rintro _ ⟨y, rfl⟩
        exact ⟨g⁻¹ • y, hφ.map_smul _ _⟩
    · show L.neckTime x < 2 * T - 0
      rw [hlc x hx]
      linarith
  obtain ⟨b, b₂, a₀, hb1, hb2, hb3, hb4⟩ := Place.exists_isImage_isImage (F := F ∘ ψ) hL.isPart hi
    (fun x hx => (congrArg F (hψi x (by rw [hlc x hx]; linarith))).trans
      (hFi x fun h1 => hx (subset_closure h1))) (a := a') fun q hq x hx => by
      have h1 : x ∉ closure (range φ) := disjoint_left.1 (had q hq) hx
      obtain ⟨y, rfl⟩ := hL.compl_subset fun h2 => h1 (subset_closure h2)
      exact ⟨y, h1, rfl⟩
  have h1 := hn.append_congr (m := []) hX hb4 ((IsSeparated.of_isImage (hF.comp hψ) haa).1 ha)
  have h2 := hn.append_congr (m := []) hY
    (Place.forall₂_isMove_of_isImage (hF.comp hψ) haa hb2 hb4) ha
  have h3 : List.Forall₂ (Place.IsImage F) (b₂.map (Place.map hψ)) a₀ :=
    List.forall₂_map_left_iff.2 (hb2.imp fun _ _ hp => hp.of_comp hψ)
  have h4 := (IsSeparated.of_isImage hF h3).2 h1.1
  have h5 : List.Forall₂ (Place.IsImage (Y := X'.toPiece) i') b (b₂.map (Place.map hψ)) := by
    refine List.forall₂_map_right_iff.2
      (List.forall₂_iff_zip.2 ⟨hb1.length_eq, fun {p p'} hp => ?_⟩)
    have h5 : p.IsImage i p' := (List.forall₂_iff_zip.1 hb1).2 hp
    have h6 (x) (hx : x ∈ p.region) : ψ (i x) = i' x :=
      hψi x (by linarith [hlc x (hb3 p (List.of_mem_zip hp).1 hx)])
    have h7 := Place.isImage_map hψ p'
    refine ⟨?_, fun x hx => (congrArg (p'.map hψ).toFun (h6 x hx).symm).trans
      ((h7.apply_eq _ (h5.region_eq.superset (mem_image_of_mem i hx))).trans (h5.apply_eq x hx))⟩
    rw [h7.region_eq, h5.region_eq]
    exact (image_image _ _ _).trans (image_congr h6)
  have h6 := hε b _ b₂ (fun p hp x hx => ?_) h5 hb1 h4
  · rw [List.nil_append, List.nil_append] at h1 h2
    rw [h1.2, h2.2, h6, hε' _ _ h4 h3, Units.val_mul, mul_assoc, ← mul_assoc (ε' : ℤ),
      Int.units_coe_mul_self, one_mul]
  · show L.neckTime x < 0
    linarith [hlc x (hb3 p hp hx)]

end FurtherProofs.PropertyP
