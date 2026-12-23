/-
The foams in space span the foams between all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.FoamRelations
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SquareSpan

/-!
# The foams in space span all foams

The 2-morphisms of `FoamCat.Sl2.AllWebs m False ℤ` are classes of combinations of elementary foams.
Up to relations all foams between two webs are drawn in one square with membranes and dots, so they
are combinations of foams in space. A combination of these is zero if and only if it evaluates to
zero however it is closed off.

* `FoamCat.Sl2.AllWebs.exists_isPiece_of_leads`: what is drawn in a square is a foam in space.
* `FoamCat.Sl2.AllWebs.exists_whisk_eq`: foams between webs with repeated levels.
* `FoamCat.Sl2.AllWebs.span_isClassOf_eq_top`: the foams in space span all 2-morphisms.
* `FoamCat.Sl2.AllWebs.exists_surjective_isClassOf`: **the 2-morphisms are the combinations of foams
  in space**, up to the relation of the universal construction.
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-! ### Moved composites -/

variable {B B' : Set (ℤ × ℤ)} {H₀ H : ℤ × ℤ →₀ ℤ} {l : List Move} {T : Continuation H₀ H} {d : ℤ}

/-- A composite can be moved. -/
theorem _root_.FoamCat.Sl2.IsComposite.exists_add (h : IsComposite B l T d) {z : ℤ × ℤ}
    (hz : ∀ p ∈ B, z + p ∈ B') : ∃ T' : Continuation (moveHeight z H₀) (moveHeight z H),
      IsComposite B' (l.map (Move.add z)) T' d := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | @membrane l H H' T d S p c h hp hc hH' hS ih =>
    obtain ⟨T', hT'⟩ := ih
    obtain rfl := hH'
    rw [moveHeight_add_single]
    obtain ⟨S', hS'⟩ := exists_membrane (moveHeight z H) (z + p) (δ := c) (by
      rintro rfl
      simp at hc)
    have := hT'.membrane (hz p hp) hc rfl hS'
    simp only [thinDegree, hexNeighbour_add, moveHeight_add_apply] at this
    exact ⟨_, by simpa [Move.add, thinDegree] using this⟩
  | @dot l H T d h e hl hr ih =>
    obtain ⟨T', hT'⟩ := ih
    obtain ⟨e', he'⟩ := exists_segmentOf_eq (H := moveHeight z H)
      (s := (z + (segmentOf H e).1, (segmentOf H e).2)) (by
        rw [jump_moveHeight]
        exact jump_segmentOf_ne H e)
    have := hT'.dot e' (by rw [he', (leftBrick_rightBrick_add _ _).1]; exact hz _ hl)
      (by rw [he', (leftBrick_rightBrick_add _ _).2]; exact hz _ hr)
    exact ⟨_, by simpa [Move.add, he'] using this⟩

/-- Membranes of a composite. -/
theorem _root_.FoamCat.Sl2.IsComposite.mem_of_membrane_mem (h : IsComposite B l T d) {p : ℤ × ℤ}
    {c : ℤ} (hp : .membrane p c ∈ l) : p ∈ B := by
  induction h with
  | nil => simp at hp
  | membrane _ hp' _ _ _ ih =>
    rcases List.mem_append.1 hp with hp | hp
    · exact ih hp
    · obtain ⟨rfl, -⟩ := Move.membrane.inj (List.mem_singleton.1 hp)
      exact hp'
  | dot _ _ _ _ ih => exact ih (by simpa using hp)

/-- A moved composite as a combination of composites. -/
theorem place_prod (z : ℤ × ℤ) (l : List Move) :
    place z (l.map (ι _)).prod = ((l.map (Move.add z)).map (ι _)).prod := by
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg _ (List.map_congr_left fun x _ => place_ι _ x)

/-! ### Repeated levels -/

/-- Rows that move past a repeated level, with repeated levels above and below. -/
theorem rows_append_replicate (v : List Row) (s t : ℕ) (j : ℤ) :
    rowsDown (v ++ List.replicate t 0) (s + j) = (rowsDown v j).map (Move.add (0, s)) ∧
      rowsUp (v ++ List.replicate t 0) (s + j) = (rowsUp v j).map (Move.add (0, s)) := by
  induction v generalizing j with
  | nil =>
    induction t generalizing j with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      have := ih (j + 1)
      rw [List.nil_append, ← add_assoc] at this
      simp [List.replicate_succ, rowsDown, rowsUp, rowDown, rowUp, this]
  | cons r v ih =>
    have := ih (j + 1)
    rw [← add_assoc] at this
    simp [rowsDown, rowsUp, rowDown, rowUp, this, Move.add]

/-- The surfaces of foams between webs with repeated levels. -/
theorem draw_whisk_replicate (s t : ℕ) (σ : Cell) :
    draw (whisk ℤ (List.replicate s 0) (List.replicate t 0) σ) = place (0, s) (draw σ) := by
  have h : draw.comp (whisk ℤ (List.replicate s 0) (List.replicate t 0)) =
      ((place (0, s)).restrictScalars ℤ).comp draw := by
    refine FreeAlgebra.hom_ext (funext fun l => ?_)
    obtain ⟨u, ⟨⟨h', a, b, P⟩, hP⟩, v⟩ := l
    simp only [Function.comp_apply, AlgHom.comp_apply, whisk_ι, draw, FreeAlgebra.lift_ι_apply,
      AlgHom.restrictScalars_apply, List.length_append, List.length_replicate, Nat.cast_add]
    have hrows := rows_append_replicate v s t (u.length + 1)
    rw [← add_assoc] at hrows
    cases P with
    | sphere => exact (AlgHom.commutes ..).symm
    | dot i => simp [Piece.draw, place_ι, Move.add]
    | rowDot r i t => cases t <;> simp [Piece.draw, place_ι, Move.add, add_assoc]
    | stretch => simp only [Piece.draw, hrows, place_prod]
    | shrink => simp only [Piece.draw, hrows, place_prod]
    | membrane r' r i c => simp [Piece.draw, place_ι, Move.add, add_assoc]
  exact DFunLike.congr_fun h σ

/-! ### Composites as foams in space -/

variable {m : ℕ} {ℓ ℓ' : Labels m} {u v : List Row}

/-- **What is drawn in a square** is a foam in space. -/
theorem exists_isPiece_of_leads (hu : IsWeb ℓ ℓ' (height (labelLevel ℓ) u))
    (hv : IsWeb ℓ ℓ' (height (labelLevel ℓ) v)) (n : ℕ) :
    ∃ N : ℕ, ∀ (k e s t a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      IsLadderDisc (k + m + e) (s + u.length + t) a U → ∀ (σ : Cell) (l : List Move) (d : ℤ),
        draw σ = (l.map (ι _)).prod →
          Leads n (height (labelLevel ℓ) u) (height (labelLevel ℓ) v) l d → ∃ P : LocalTerm 2,
            IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t u) (padRows s t v) P ∧
              EvaluatesLike (k + m + e) k a U (labelLevel ℓ) (padRows s t u) (padRows s t v)
                (whisk ℤ (List.replicate s 0) (List.replicate t 0) σ) P := by
  obtain ⟨N₁, h₁⟩ := hu.exists_sameRows hv
  obtain ⟨N₂, h₂⟩ := hu.exists_seenAt hv
  refine ⟨N₁ + N₂ + n + 1, fun k e s t a U hk he hs ht hU σ l d hσ hl => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = s + u.length + t := ⟨_, rfl⟩
  rw [← hL] at hU
  have hlen : (padRows s t u).length = L := by simp [padRows, hL, add_assoc]
  have hR : {p : ℤ × ℤ | 0 < p.1 ∧ p.1 < (k + m + e : ℕ) ∧ 0 < p.2 ∧ p.2 < L} ⊆
      ladderBricks (k + m + e) L := fun p ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩
  -- the composite in the frame
  have comp : ∀ {H H' : ℤ × ℤ →₀ ℤ}, SeenAt (k + m + e) L a (k, s) (height (labelLevel ℓ) u)
      (height (labelLevel ℓ) v) H H' → ∃ T : Continuation H H', IsComposite
        {p : ℤ × ℤ | 0 < p.1 ∧ p.1 < (k + m + e : ℕ) ∧ 0 < p.2 ∧ p.2 < L}
          (l.map (Move.add (k, s))) T d := fun {H H'} h => by
    obtain ⟨c, hc⟩ := h.seen
    have hz : ∀ G : ℤ × ℤ →₀ ℤ, moveHeight (k, s) (moveHeight (-((k : ℤ), (s : ℤ))) G) = G :=
      fun G => by simpa using moveHeight_neg_moveHeight (-((k : ℤ), (s : ℤ))) G
    obtain ⟨T, hT⟩ := hl.exists_isComposite (moveHeight (-((k : ℤ), (s : ℤ))) H)
      (moveHeight (-((k : ℤ), (s : ℤ))) H') c (fun p hp => by
        rw [mem_box] at hp
        rw [moveHeight_apply, neg_neg, Prod.mk_add_mk, hc _ _ (by omega) (by omega) (by omega)
          (by omega), add_sub_cancel_left, add_sub_cancel_left]) fun p => by
        rw [moveHeight_apply, moveHeight_apply, neg_neg]
        exact h.change p
    have := hT.exists_add (z := (k, s)) (B' := {p : ℤ × ℤ | 0 < p.1 ∧ p.1 < (k + m + e : ℕ) ∧
      0 < p.2 ∧ p.2 < L}) fun p hp => by
        rw [mem_box] at hp
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
        omega
    rwa [hz, hz] at this
  obtain ⟨H₁, H₁', hH₁, -⟩ := h₂ k e s L a 0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ho, hrows⟩ := h₁ k e s L a (by omega) (by omega) (by omega) (by omega) hH₁
  obtain ⟨T₁, hT₁⟩ := comp hH₁
  have hin : IsInner (k + m + e) L (l.map (Move.add (k, s))) := fun p c hp =>
    hT₁.mem_of_membrane_mem hp
  obtain ⟨Q, hQ⟩ := (hT₁.mono hR).exists_piece hU subset_rfl (hrows hH₁).1.straight hin
  refine ⟨Q, fun H H' hH => ?_, fun H H' V hH hV => ?_⟩
  all_goals
    rw [hlen, seenAt_padRows] at hH
    obtain ⟨T', D, hT', hD, hA⟩ := hQ H H' (hrows hH).1 (hH₁.add_eq hH)
  · exact ⟨D, hD⟩
  obtain ⟨K, _, θ, φ, hθ, hφθ, h0, hX⟩ := exists_opposite_variables
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  have hs := (hrows hH).1.straight'
  obtain ⟨⟨⟨F, f⟩, hf, hF⟩, hm⟩ := (hT'.hasMatrix hφ hg hA).transfer hφ hg hU
    ⟨hs, hs, fun _ _ _ _ _ _ => rfl⟩ (h₁ k e s L a (by omega) (by omega) (by omega) (by omega) hH).1
    (add_comm _ _) (fun b => ⟨b, fun _ _ _ _ _ _ _ => rfl⟩) ⟨_, Submodule.subset_span
      ⟨_, T', d, 1, 0, hT', hin, MvPolynomial.isHomogeneous_one _ _, rfl⟩, one_smul _ _⟩ hD hV
  obtain rfl : F = _ := hF
  obtain rfl := hm.value_eq hθ hφθ hφ hg (frameValues_le hf)
  have e : Move.add ((k : ℤ), 0) ∘ Move.add (0, s) = Move.add (k, s) := funext fun x => by
    cases x <;> simp [Move.add, ← add_assoc]
  rw [← e, ← List.map_map] at hf
  rwa [hlen, draw_whisk_replicate, hσ, place_prod, place_prod]

variable {Z : Prop} {R : Type} [CommRing R] {x y : AllWebs m Z R}

/-- **Foams between webs with repeated levels** are foams between the webs. -/
theorem exists_whisk_eq {s t : ℕ} {f g : x ⟶ y} (η : pad s t f ⟶ pad s t g) :
    ∃ σ ∈ cells R Row.act Gen.reg Gen.dom Gen.cod (x.map labelLevel) f.hom.1 g.hom.1, ∃ hσ,
      Hom₂.mk (relations Z) (whisk R (List.replicate s 0) (List.replicate t 0) σ) hσ = η.hom := by
  let p (n : ℕ) (z : AllWebs m Z R) : z ⟶ z :=
    Bicategory.InducedBicategory.mkHom ⟨List.replicate n 0, wordAct_replicate z n⟩
  have iso : ∀ n z, Nonempty (p n z ≅ 𝟙 z) := fun n z => by
    obtain ⟨σ, hσ, τ, hτ, -, -, h₁, h₂⟩ := exists_inverse_of_filter_eq Z R (z.map labelLevel)
      (u := List.replicate n 0) (u' := []) (by simp)
    exact ⟨Bicategory.InducedBicategory.isoMk ⟨Hom₂.mk _ σ hσ, Hom₂.mk _ τ hτ,
      Hom₂.mk_eq_mk_iff.2 h₁, Hom₂.mk_eq_mk_iff.2 h₂⟩⟩
  obtain ⟨e⟩ := iso s y
  obtain ⟨e'⟩ := iso t x
  have := Functor.Full.of_iso
    ((Bicategory.postcomposing x y y).mapIso e ≪≫ Bicategory.rightUnitorNatIso x y).symm
  have := Functor.Full.of_iso
    ((Bicategory.precomposing x x y).mapIso e' ≪≫ Bicategory.leftUnitorNatIso x y).symm
  obtain ⟨θ, rfl⟩ := ((Bicategory.postcomposing x y y).obj (p s y)).map_surjective
    (X := p t x ≫ f) (Y := p t x ≫ g) η
  obtain ⟨ζ, rfl⟩ := ((Bicategory.precomposing x x y).obj (p t x)).map_surjective θ
  obtain ⟨ζ⟩ := ζ
  obtain ⟨σ, hσ, rfl⟩ := Hom₂.exists_mk ζ
  have e : whisk R (List.replicate s 0) (List.replicate t 0) σ =
      whisk R (List.replicate s 0) [] (whisk R [] (List.replicate t 0) σ) := by
    rw [whisk_whisk, List.append_nil, List.append_nil]
  exact ⟨σ, hσ, e ▸ Hom₂.whisk_mem_cells_of_eq _ [] rfl (List.append_nil _) (List.append_nil _)
    (Hom₂.whisk_mem_cells_of_eq [] _ (wordAct_replicate x t) rfl rfl hσ), Hom₂.mk_congr e⟩

/-! ### All foams -/

attribute [local instance] InducedLinear.homPreadditive

/-- The foams in space span the 2-morphisms between webs with equally many repeated levels. -/
theorem exists_span_eq_top {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ (k e s t a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U →
        Submodule.span ℤ {η : pad s t f ⟶ pad s t g | ∃ P : LocalTerm 2,
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t g.hom.1) P ∧
            IsClassOf (k + m + e) k a U ℓ P η} = ⊤ := by
  have hl : Option.map labelLevel x = some (labelLevel ℓ) := congrArg _ hx
  obtain ⟨n, hn⟩ := exists_cells_le_squareCells hx (hy ▸ Option.some_ne_none ℓ') f g
  obtain ⟨N, hN⟩ := exists_isPiece_of_leads (isWeb_hom hx hy f) (isWeb_hom hx hy g) n
  rw [squareCells, ← hl] at hn
  refine ⟨N, fun k e s t a U hk he hs ht hU => eq_top_iff.2 fun η _ => ?_⟩
  obtain ⟨σ, hσ, hσ', hη⟩ := exists_whisk_eq η
  obtain ⟨τ, hτ, ρ, hρ, rfl⟩ := Submodule.mem_sup.1 (hn hσ)
  obtain ⟨i, c, p, rfl⟩ := Submodule.mem_span_set'.1 hτ
  choose l d hl hl' using fun j => (p j).2.2
  choose P hP hev using fun j => hN k e s t a U hk he hs ht hU _ _ _ (hl j) (hl' j)
  have hmem := fun j => Hom₂.whisk_mem_cells_of_eq (List.replicate s 0) _ (wordAct_replicate x t)
    (List.append_assoc ..) (List.append_assoc ..) (p j).2.1
  have hρ' := whisk_mem_ideal (a := x.map labelLevel) (List.replicate s 0) (List.replicate t 0)
    ((congrArg (fun z => ρ ∈ ideal ℤ Row.act Gen.reg Gen.dom Gen.cod (relations False) z f.hom.1
      g.hom.1) (wordAct_replicate x t)).mpr hρ)
  rw [List.append_assoc, List.append_assoc] at hρ'
  let θ (j : Fin i) : pad s t f ⟶ pad s t g := ⟨Hom₂.mk _ _ (hmem j)⟩
  obtain rfl : ∑ j, c j • θ j = η := by
    refine Bicategory.InducedBicategory.hom₂_ext
      ((mk_sum_smul (η := θ) Finset.univ c hmem fun _ => rfl).symm.trans (Eq.trans ?_ hη))
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simp only [map_add, map_sum, map_zsmul, sub_add_cancel_left]
    exact neg_mem hρ'
  exact sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨P j, hP j, _, hmem j, rfl, hev j⟩)

/-- **The foams in space span all 2-morphisms.** The webs `f` and `g` are drawn with `s` repeated
levels above and `t` and `t'` below, between `k` and `e` columns of bricks. -/
theorem span_isClassOf_eq_top {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ (k e s t t' a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U →
          Submodule.span ℤ {η : pad s t f ⟶ pad s t' g | ∃ P : LocalTerm 2,
            IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1)
              P ∧ IsClassOf (k + m + e) k a U ℓ P η} = ⊤ := by
  obtain ⟨N, hN⟩ := exists_span_eq_top hx hy (pad 0 g.hom.1.length f) (pad 0 f.hom.1.length g)
  refine ⟨N + g.hom.1.length, fun k e s t t' a U hk he hs ht hlen hU => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_right ht)
  obtain rfl : t' = f.hom.1.length + t := by omega
  have eq : ∀ (i : ℕ) (f : x ⟶ y), pad s (i + t) f = pad s t (pad 0 i f) := fun i f =>
    Bicategory.InducedBicategory.hom_ext (Subtype.ext (by simp [pad, padRows]))
  suffices key : ∀ F G : x ⟶ y, F = pad s t (pad 0 g.hom.1.length f) →
      G = pad s t (pad 0 f.hom.1.length g) → Submodule.span ℤ {η : F ⟶ G | ∃ P : LocalTerm 2,
        IsPiece (k + m + e) k a U (labelLevel ℓ) F.hom.1 G.hom.1 P ∧
          IsClassOf (k + m + e) k a U ℓ P η} = ⊤ from key _ _ (eq _ f) (eq _ g)
  rintro _ _ rfl rfl
  exact hN k e s t a U (by omega) (by omega) (by omega) (by omega) (by
    convert hU using 1
    simp [pad, padRows]
    omega)

/-- **The 2-morphisms are the combinations of foams in space**, up to the relation of the universal
construction. The combinations of foams in space from `f` to `g` are sent onto the 2-morphisms, and
a combination is sent to zero if and only if it evaluates to zero however it is closed off. -/
theorem exists_surjective_isClassOf {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g : x ⟶ y) :
    ∃ N : ℕ, ∀ k e : ℕ, N ≤ k → N ≤ e → ∃ M : ℕ, ∀ (s t t' a : ℕ) (U : Set (ℝ × ℝ)),
      M ≤ s → M ≤ t → f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U →
          ∃ Φ : ({P : LocalTerm 2 // IsPiece (k + m + e) k a U (labelLevel ℓ)
              (padRows s t f.hom.1) (padRows s t' g.hom.1) P} →₀ ℤ) →ₗ[ℤ] (pad s t f ⟶ pad s t' g),
            Function.Surjective Φ ∧
            (∀ P η, Φ (single P 1) = η ↔ IsClassOf (k + m + e) k a U ℓ P.1 η) ∧
            ∀ c, Φ c = 0 ↔ ∀ {H H' : ℤ × ℤ →₀ ℤ} (V : _ → FoamBetween (web H) (web H')),
              SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) f.hom.1)
                (height (labelLevel ℓ) g.hom.1) H H' →
              (∀ P : Subtype _, LocalTerm.IsRealizedBy P.1 U (V P)) →
              ∀ (A : FoamBetween .empty (web H)) (B : FoamBetween (web H') .empty),
                c.sum (fun P n => n • oppositeValue
                  (((A.stack (V P)).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) = 0 := by
  obtain ⟨N₁, h₁⟩ := existsUnique_isClassOf hx hy f g
  obtain ⟨N₂, h₂⟩ := span_isClassOf_eq_top hx hy f g
  obtain ⟨N₃, h₃⟩ := sum_smul_eq_zero_iff hx hy f g
  refine ⟨N₁ + N₂ + N₃, fun k e hk he => ?_⟩
  obtain ⟨M, hM⟩ := h₁ k e (by omega) (by omega)
  refine ⟨M + N₂ + N₃, fun s t t' a U hs ht hlen hU => ?_⟩
  choose cls hcls huniq using fun P : {P : LocalTerm 2 // IsPiece (k + m + e) k a U (labelLevel ℓ)
    (padRows s t f.hom.1) (padRows s t' g.hom.1) P} =>
      (hM s t t' a U (by omega) (by omega) hlen hU P.1 P.2).1
  refine ⟨Finsupp.linearCombination ℤ cls, ?_, fun P η => ?_, fun c => ?_⟩
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← h₂ k e s t t' a U
      (by omega) (by omega) (by omega) (by omega) hlen hU]
    refine Submodule.span_mono ?_
    rintro η ⟨P, hP, hη⟩
    exact ⟨⟨P, hP⟩, (huniq ⟨P, hP⟩ η hη).symm⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    exact ⟨fun h => h ▸ hcls P, fun h => (huniq P η h).symm⟩
  · exact h₃ k e s t t' a U (by omega) (by omega) (by omega) (by omega) hlen hU c.support c
      (fun P => P.2) hcls

end FoamCat.Sl2.AllWebs
