/-
Twisted spaces are changed so that a part of them respects the complex structures.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField

/-!
# Parts which respect the complex structures

A piece is embedded in a twisted space, and off a compact set the embedding respects the spin
structures and the complex structures.  Then the frame and the complex structure of the space are
changed so that the embedding respects them everywhere.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_carriesField`: the new space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.TwistedSpace

/-- **A twisted space is changed** so that the piece `W` is a part of it with its complex structure,
if this is so off a compact subset of `W` and if one comes from there to the torus ends. -/
theorem exists_carriesField {X : TwistedSpace} {W : Piece (Fin 2 → ℤˣ) pairTwist} [Nonempty W]
    {σ : W → X.toPiece} (hσ : Piece.IsPart σ) {w : W → ℍ[ℝ]} (hw : Piece.IsField w) {U : Opens W}
    {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} (hUc : IsCompact (U : Set W)ᶜ)
    (hσw : Piece.CarriesField (X := W.restrict U hU) (fun x : U => σ x) (fun x : U => w x)
      X.complexField)
    (hd : ∀ z ∉ U, ∃ y ∈ U, Joined z y ∧ ∀ t, ∃ x : X.toPiece, t < X.time x ∧
      JoinedIn (σ '' (U : Set W)ᶜ)ᶜ (σ y) x) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece) (r : ℝ), Piece.IsPart g ∧
      Function.Surjective g ∧ Piece.CarriesField (g ∘ σ) w Y.complexField ∧
      (∀ {V : Opens X.toPiece} (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V),
        Disjoint (V : Set X.toPiece) (σ '' (U : Set W)ᶜ) → Piece.CarriesField
          (X := X.toPiece.restrict V hV) (fun x : V => g x) (fun x : V => X.complexField x.1)
            Y.complexField) ∧
      (∀ x ∉ σ '' (U : Set W)ᶜ, Y.time (g x) = lateTime (X.time x - r)) ∧
      ∃ K, IsCompact K ∧ ∀ x ∉ K, ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
        mfderiv (𝓡 4) (𝓡 4) g x (X.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (g x) := by
  classical
  let t₀ : X.toPiece → ℝ := X.time
  have ht₀ : Continuous t₀ := X.isEndSystem.contMDiff.continuous
  have hZ : IsCompact (σ '' (U : Set W)ᶜ) := hUc.image hσ.contMDiff.continuous
  obtain ⟨b, hb⟩ := (hZ.image ht₀).bddAbove
  have hc₀ : 0 ≤ |b| + 1 := by positivity
  have hZc : ∀ z ∈ σ '' (U : Set W)ᶜ, t₀ z < |b| + 1 := fun z hz =>
    ((hb (mem_image_of_mem t₀ hz)).trans (le_abs_self b)).trans_lt (lt_add_one _)
  set c₀ : ℝ := |b| + 1
  let V : Opens X.toPiece := ⟨(σ '' (U : Set W)ᶜ)ᶜ, hZ.isClosed.isOpen_compl⟩
  have hV (g : Fin 2 → ℤˣ) : ∀ x ∈ V, g • x ∈ V := by
    rintro x hx ⟨y, hy, hyx⟩
    exact hx ⟨g⁻¹ • y, fun h => hy (by simpa using hU g _ h), by
      rw [hσ.map_smul, hyx, inv_smul_smul]⟩
  have hmV (x : U) : σ x ∈ V := fun h => (hσ.injective.mem_set_image.1 h) x.2
  have hm' := (hσ.comp (Piece.isEmbedding_val U hU).isPart).codRestrict hσw V hV hmV
  have hfill := Piece.isFilling_codRestrict (X := X.toPiece) ht₀ X.isEndSystem.isCompact_le hZc
    disjoint_compl_left hUc hmV hm'.1 (fun O hO hZO => by
      filter_upwards [(hO.preimage hσ.contMDiff.continuous).mem_nhdsSet.2
        (image_subset_iff.1 hZO)] with x hx _ using hx) fun O hO hUO => by
      convert (hσ.isOpenEmbedding.isOpenMap O hO).isClosed_compl using 1
      ext y
      constructor
      · rintro ⟨hy, hyO⟩ ⟨x, hx, rfl⟩
        exact hyO x (not_not.1 fun h => hy ⟨x, h, rfl⟩) hx rfl
      · exact fun hy => ⟨fun h => hy (image_mono hUO h), fun x _ hx hxy => hy ⟨x, hx, hxy⟩⟩
  obtain ⟨n, Φ, hΦ⟩ := exists_ends hV hc₀ (by
    convert isClosed_univ
    exact eq_univ_of_forall fun x => (em (x ∈ V)).imp_right fun hx =>
      (hZc x (not_not.1 hx)).le)
  obtain ⟨Y, ι, s, c₁, -, hι, hs, hιf, hsf, hιs, hιs', hY, hYt, hYm⟩ := hfill.exists_twistedSpace hΦ
    (fun z hz => by
      obtain ⟨y, hy, hzy, h⟩ := hd z hz
      refine ⟨y, hy, hzy, fun t => ?_⟩
      obtain ⟨x, hx, hyx⟩ := h (t + c₀)
      exact ⟨⟨x, hyx.target_mem⟩, lt_sub_iff_add_lt.2 hx, hyx.joined_subtype⟩)
    (X.isEndField.restrict V hV c₀) hw.contMDiff hw.mul_self hw.smul hm'.2
  obtain ⟨v₀⟩ : Nonempty V := by
    obtain ⟨z⟩ := ‹Nonempty W›
    by_cases hz : z ∈ U
    · exact ⟨⟨_, hmV ⟨z, hz⟩⟩⟩
    · obtain ⟨y, hy, -⟩ := hd z hz
      exact ⟨⟨_, hmV ⟨y, hy⟩⟩⟩
  let f : X.toPiece → Y.toPiece := fun x => if hx : x ∈ V then ι ⟨x, hx⟩ else ι v₀
  have hf (x : V) : f x = ι x := dif_pos x.2
  have hfV : Piece.IsPartOn f V :=
    (Piece.isPartOn_iff_isPart_restrict (hU := hV)).2 (by rwa [funext hf])
  obtain ⟨g, hg, hgs, hgf⟩ := hσ.exists_union (subset_univ _) (Piece.isPartOn_univ.2 hs) hfV
    (fun x _ hx => (hf ⟨σ x, hmV ⟨x, not_not.1 hx⟩⟩).trans (hιs x (not_not.1 hx))) (by
      rintro x hx ⟨y, hy, hyx⟩
      exact hy (hιs' ⟨x, hx⟩ y (hyx.trans (hf ⟨x, hx⟩)).symm).1)
  have hgι (x : V) : g x = ι x := (hgf x x.2).trans (hf x)
  have hgσ : g ∘ σ = s := funext fun x => hgs x trivial
  refine ⟨Y, g, c₀ + c₁, hg, fun y => ?_, hgσ ▸ hsf, fun {V'} hV' hd' => ?_, fun x hx => ?_,
    {x | X.time x ≤ c₀ + c₁} ∪ σ '' (U : Set W)ᶜ, (X.isEndSystem.isCompact_le _).union hZ,
    fun x hx => ?_⟩
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hY y
    · exact ⟨x.1, hgι x⟩
    · exact ⟨σ x, hgs x trivial⟩
  · have h1 := Piece.isEmbedding_val V' hV'
    obtain ⟨h2, h3⟩ := h1.isPart.codRestrict (h1.carriesField
      (s := fun x : V' => X.complexField x.1) (s' := X.complexField) fun _ => rfl) V hV
        fun x => disjoint_left.1 hd' x.2
    exact (congrArg (Piece.CarriesField (X := X.toPiece.restrict V' hV') · _ _)
      (funext fun x : V' => hgι ⟨x, disjoint_left.1 hd' x.2⟩)).mpr (hιf.comp h3 hι h2)
  · exact (congrArg Y.time (hgι ⟨x, hx⟩)).trans ((hYt ⟨x, hx⟩).trans (by rw [sub_sub]))
  · rw [mem_union, not_or] at hx
    obtain ⟨A, hA, hA'⟩ := hYm ⟨x, hx.2⟩ (lt_sub_iff_add_lt'.2 (not_le.1 hx.1))
    have h1 := Piece.mfderiv_restrict (U := V) (x := ⟨x, hx.2⟩)
      ((hg.contMDiff x).mdifferentiableAt (by simp))
    rw [funext hgι] at h1
    refine ⟨A, hA, fun i => (congrArg (fun B => B (X.toPiece.frame i x)) h1).symm.trans ?_⟩
    rw [hgι ⟨x, hx.2⟩]
    exact hA' i

end FurtherProofs.PropertyP.TwistedSpace
