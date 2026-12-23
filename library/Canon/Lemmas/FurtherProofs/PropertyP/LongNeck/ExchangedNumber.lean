/-
The numbers of a twisted space in which a half is exchanged.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces

/-!
# The numbers of a space in which a half is exchanged

A half is cut out of a twisted space, and another half with the same neck is put in its place.  If
the numbers of the unions of both halves with the rest are proportional, then so are those of the
two spaces.

## Main results

* `FurtherProofs.PropertyP.Place.IsImage.of_apply_eq`: two images of a place.
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_number_eq_mul`: the numbers.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- If two places are images of one place, then one of them is the image of the other. -/
theorem Place.IsImage.of_apply_eq {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q}
    {f : X → Y} {h : X → Z} {F : Y → Z} {p : Place X} {p' : Place Y} {p'' : Place Z}
    (hf : p.IsImage f p') (hh : p.IsImage h p'') (hF : ∀ x ∈ p.region, F (f x) = h x) :
    p'.IsImage F p'' where
  region_eq := by rw [hh.region_eq, hf.region_eq, image_image, image_congr hF]
  apply_eq := by
    rw [hf.region_eq]
    rintro _ ⟨x, hx, rfl⟩
    rw [hF x hx, hh.apply_eq x hx, hf.apply_eq x hx]

theorem Place.forall₂_isImage_of_apply_eq {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q}
    {f : X → Y} {h : X → Z} {F : Y → Z} {l : List (Place X)} {l' : List (Place Y)}
    {l'' : List (Place Z)} (hf : List.Forall₂ (IsImage f) l l') (hh : List.Forall₂ (IsImage h) l l'')
    (hF : ∀ p ∈ l, ∀ x ∈ p.region, F (f x) = h x) : List.Forall₂ (IsImage F) l' l'' := by
  induction hf generalizing l'' with
  | nil =>
    obtain rfl := List.forall₂_nil_left_iff.1 hh
    exact .nil
  | cons hp _ ih =>
    obtain ⟨p'', l'', hp'', hl'', rfl⟩ := List.forall₂_cons_left_iff.1 hh
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hF
    exact .cons (hp.of_apply_eq hp'' h1) (ih hl'' h2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The numbers are proportional** if a half is exchanged and the numbers of the unions are. -/
theorem TwistedHalf.IsComplement.exists_number_eq_mul {n : Counting} (hn : IsInvariant n)
    {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X X' Y : TwistedSpace}
    {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece} (hL : L.IsComplement l φ)
    (hX : X.IsConnected) {i : OpenPartialHomeomorph L.toPiece X'}
    {j : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ} (h : L.IsUnion R' X' i j T)
    (hX' : X'.IsConnected) {ν : X'.toPiece → Y.toPiece} (hν : Piece.IsPart ν) (hνs : Surjective ν)
    (hνK : ∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ a,
      mfderiv (𝓡 4) (𝓡 4) ν x (X'.toPiece.frame a x) = Y.toPiece.frame a (ν x))
    {W : Opens X.toPiece} {hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W}
    (hWφ : Disjoint (W : Set X.toPiece) (range φ)) {ι : X.toPiece → Y.toPiece}
    (hι : ∀ x, l x ∉ range φ → ι (l x) = ν (i x))
    (hc : ∀ (X₁ : TwistedSpace) i₁ j₁, L.IsUnion R X₁ i₁ j₁ T → X₁.IsConnected →
      ∃ r : ℚ, r ≠ 0 ∧ ∀ (p : List (Place L.toPiece)) p₁ p₂, IsSeparated p →
        (∀ q ∈ p, q.region ⊆ l ⁻¹' W) → List.Forall₂ (Place.IsImage (Y := X₁.toPiece) i₁) p p₁ →
        List.Forall₂ (Place.IsImage (Y := X'.toPiece) i) p p₂ → (n X' p₂ : ℚ) = r * n X₁ p₁) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ (p : List (Place (X.toPiece.restrict W hW))) p₁ p₂, IsSeparated p →
      List.Forall₂ (Place.IsImage (X := X.toPiece.restrict W hW) (Subtype.val : W → X.toPiece))
        p p₁ →
      List.Forall₂ (Place.IsImage fun x : W => ι x) p p₂ → (n Y p₂ : ℚ) = r * n X p₁ := by
  obtain ⟨X₁, F, i₁, j₁, h₁, ⟨hF, hFs, -, K, hK, hFK⟩, hFi, -⟩ := hL.exists_isUnion T h.one_le
  have hX₁ := (hF.isConnected_iff hFs).2 hX
  obtain ⟨r, hr, hc⟩ := hc X₁ i₁ j₁ h₁ hX₁
  obtain ⟨ε, hε⟩ := hn.part hX₁ hF hFs ⟨K, hK, fun x hx =>
    ⟨1, one_mem _, fun i => (hFK x hx i).trans (by simp [Matrix.one_apply]; rfl)⟩⟩
  obtain ⟨K', hK', hνK⟩ := hνK
  obtain ⟨ε', hε'⟩ := hn.part hX' hν hνs ⟨K', hK', fun x hx =>
    ⟨1, one_mem _, fun i => (hνK x hx i).trans (by simp [Matrix.one_apply])⟩⟩
  have : Nonempty L.toPiece := ⟨L.neck (1, Classical.arbitrary N)⟩
  obtain ⟨ρ, hρ, hρ'⟩ := (Piece.isPartOn_univ.2 hL.isPart).exists_inverse
  have hlρ (x) (hx : x ∈ W) : l (ρ x) = x := by
    obtain ⟨y, rfl⟩ := hL.compl_subset (disjoint_left.1 hWφ hx)
    rw [hρ' y trivial]
  have hρW : Piece.IsPart (X := X.toPiece.restrict W hW) fun x : W => ρ x :=
    (hρ.mono W.2 hW fun x hx => ⟨ρ x, trivial, hlρ x hx⟩).isPart_restrict
  refine ⟨ε' * r * ε, by simp [hr], fun p p₁ p₂ hp hp₁ hp₂ => ?_⟩
  have hWl {q} (hq : q ∈ p.map (Place.map hρW)) {x} (hx : x ∈ q.region) : l x ∈ W := by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := hx
    exact (congrArg (· ∈ W) (hlρ y hy)).mpr hy
  have hq : ∀ q ∈ p.map (Place.map hρW), q.region ⊆ {x | L.neckTime x < 1} := fun q hq x hx => by
    show L.neckTime x < 1
    rw [hL.neckTime_eq x (disjoint_left.1 hWφ (hWl hq hx))]
    norm_num
  obtain ⟨a₁, m₁, ha₁, -⟩ := h₁.exists_places (m := []) hq (by simp)
  obtain ⟨a₂, m₂, ha₂, -⟩ := h.exists_places (m := []) hq (by simp)
  have h1 : List.Forall₂ (Place.IsImage F) a₁ p₁ := by
    refine Place.forall₂_isImage_of_apply_eq ha₁ (h := l) ?_ fun q hq x hx =>
      hFi x (disjoint_left.1 hWφ (hWl hq hx))
    rw [show (Subtype.val : W → X) = l ∘ fun x : W => ρ x from funext fun x => (hlρ x x.2).symm]
      at hp₁
    exact List.forall₂_map_left_iff.2 (hp₁.imp fun q q' hq => hq.of_comp hρW)
  have h2 : List.Forall₂ (Place.IsImage ν) a₂ p₂ := by
    refine Place.forall₂_isImage_of_apply_eq ha₂ (h := ι ∘ l) ?_ fun q hq x hx =>
      (hι x (disjoint_left.1 hWφ (hWl hq hx))).symm
    rw [show (fun x : W => ι x) = (ι ∘ l) ∘ fun x : W => ρ x from
      funext fun x => congrArg ι (hlρ x x.2).symm] at hp₂
    exact List.forall₂_map_left_iff.2 (hp₂.imp fun q q' hq => hq.of_comp hρW)
  have h3 := (IsSeparated.of_isImage hρW (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun q _ => Place.isImage_map hρW q))).1 hp
  have h4 := hc _ a₁ a₂ h3 (fun q hq x hx => hWl hq hx) ha₁ ha₂
  have hz : ∀ q ∈ p.map (Place.map hρW), q.zeros ⊆ {x | L.neckTime x < 1} :=
    fun q hq' x hx => hq q hq' hx.1
  have h5 {Z : TwistedSpace} {R : TwistedHalf f' A' c} {i₀ : OpenPartialHomeomorph L.toPiece Z}
      {j₀ : OpenPartialHomeomorph R.toPiece Z} {a} (h₀ : L.IsUnion R Z i₀ j₀ T)
      (ha : List.Forall₂ (Place.IsImage (Y := Z.toPiece) i₀) (p.map (Place.map hρW)) a) :
      IsSeparated a := by
    have h5 := (h₀.isSeparated_append_iff (m := []) hz (by simp) ha .nil).2 ⟨h3, List.Pairwise.nil⟩
    rwa [List.append_nil] at h5
  have h6 : n X₁ a₁ = ε * n X p₁ := by
    rw [hε a₁ p₁ (h5 h₁ ha₁) h1, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  rw [hε' a₂ p₂ (h5 h ha₂) h2, Int.cast_mul, h4, h6, Int.cast_mul]
  ring

end FurtherProofs.PropertyP
