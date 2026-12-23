/-
Chains of tubes with one surface each in necks of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces

/-!
# Insertions in chains of tubes

A twisted space contains necks around surfaces of genus two, with several parallel copies of the
surface in each.  The necks are replaced by chains of tubes, so that each tube contains one copy.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_number_chain`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Function Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Lists of places in disjoint sets are separated. -/
private theorem isSeparated_flatMap {G α : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {L : List α} (hL : L.Nodup) {n : α → List (Place X)} {U : α → Set X}
    (hU : Pairwise (Disjoint on U)) (hn : ∀ a, IsSeparated (n a))
    (hnU : ∀ a, ∀ p ∈ n a, p.zeros ⊆ U a) :
    IsSeparated (L.flatMap n) :=
  List.pairwise_flatMap.2 ⟨fun a _ => hn a, hL.imp fun hab p hp p' hp' =>
    (hU hab).mono (hnU _ p hp) (hnU _ p' hp')⟩

namespace Place

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y} {l : List (Place X)}

/-- Places in a part of a piece have images. -/
theorem exists_forall₂_isImage {U : Set X} (hf : Piece.IsPartOn f U) (hl : ∀ p ∈ l, p.region ⊆ U) :
    ∃ l' : List (Place Y), List.Forall₂ (IsImage f) l l' := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨p', hp'⟩ := exists_isImage hf hp
    obtain ⟨l', hl'⟩ := ih hl
    exact ⟨p' :: l', .cons hp' hl'⟩

/-- Images are taken in two steps, near the surfaces. -/
theorem forall₂_isImage_of_comp {g : X → Z} {h : Y → Z} {l' : List (Place Y)} {l₁ : List (Place Z)}
    (hl' : List.Forall₂ (IsImage f) l l') (hl₁ : List.Forall₂ (IsImage g) l l₁)
    (hfg : ∀ p ∈ l, ∀ x ∈ p.region, h (f x) = g x) : List.Forall₂ (IsImage h) l' l₁ := by
  induction hl' generalizing l₁ with
  | nil => exact List.forall₂_nil_left_iff.1 hl₁ ▸ .nil
  | @cons p p' l l' hp _ ih =>
    obtain ⟨p₁, m, hp₁, hm, rfl⟩ := List.forall₂_cons_left_iff.1 hl₁
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hfg
    refine .cons ⟨?_, ?_⟩ (ih hm h2)
    · rw [hp.region_eq, hp₁.region_eq, image_image]
      exact image_congr fun x hx => (h1 x hx).symm
    · rw [hp.region_eq]
      rintro _ ⟨x, hx, rfl⟩
      rw [h1 x hx, hp₁.apply_eq x hx, hp.apply_eq x hx]

end Place

variable {N Q ι S : Type} {m : ι → ℕ} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S]
  {u u' : Fin 3 → (y : S) → TangentSpace (𝓡 3) y} {U U' : S → Matrix (Fin 4) (Fin 4) ℝ}
  {v : S → ℍ[ℝ]} {P : Option (Σ a, Fin (m a)) → Type} [∀ a, TopologicalSpace (P a)]
  [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P a)] [∀ a, MulAction (Fin 2 → ℤˣ) (P a)]
  {e : ∀ a, Fin 3 → (y : P a) → TangentSpace (𝓡 3) y} {B : ∀ a, P a → Matrix (Fin 4) (Fin 4) ℝ}
  {b : ∀ a, P a → ℍ[ℝ]} {P' : (Σ a, Fin (m a + 1)) → Type} [∀ r, TopologicalSpace (P' r)]
  [∀ r, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (P' r)] [∀ r, MulAction (Fin 2 → ℤˣ) (P' r)]
  {e' : ∀ r, Fin 3 → (y : P' r) → TangentSpace (𝓡 3) y} {B' : ∀ r, P' r → Matrix (Fin 4) (Fin 4) ℝ}
  {b' : ∀ r, P' r → ℍ[ℝ]} {L : TwistedHalf u U v} {M : ∀ a, TwistedHalf (e a) (B a) (b a)}
  {φ : ∀ a, P a → S} {jL : ∀ a, (M a).toPiece → L.toPiece} {R : TwistedHalf u' U' v}
  {M' : ∀ r, TwistedHalf (e' r) (B' r) (b' r)} {φ' : ∀ r, P' r → S}
  {jR : ∀ r, (M' r).toPiece → R.toPiece} {π : ι → N → Q} {χ : ∀ a, ℤˣ → N → P (some a)}
  {τ : ∀ a, (M (some a)).toPiece → ℝ}
  {w : ∀ a, OpenPartialHomeomorph (ℝ × N) (M (some a)).toPiece} {χ' : ∀ r, ℤˣ → N → P' r}
  {τ' : ∀ r, (M' r).toPiece → ℝ} {w' : ∀ r, OpenPartialHomeomorph (ℝ × N) (M' r).toPiece}
  {φ₁ : ℤˣ → Q → P none} {X Z : TwistedSpace} {Ψ : ℝ × Q → X.toPiece}
  {g : (M none).toPiece → X.toPiece} {ε : ℤˣ} {i : OpenPartialHomeomorph L.toPiece Z}
  {k : OpenPartialHomeomorph R.toPiece Z} {T : ℝ} {K : SurfaceNeck} {Φ : ℝ × N → K.piece}
  {E : ι → K.piece → X.toPiece}

/-- **Copies of a surface in chains of tubes**: the number of solutions on the space `X` with
insertions in its necks `E a` is that of the union `Z` of the rest of `X` and of chains of tubes
with one insertion each. -/
theorem SurfaceNeck.IsCylinder.exists_number_chain [IsManifold (𝓡 3) ∞ N] [Fintype ι]
    [Nonempty (P none)] (hK : K.IsCylinder Φ f) (hL : L.IsSum M φ jL) (hR : R.IsSum M' φ' jR)
    (hπ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) f f₁ (π a))
    (hπb : Bijective fun p : ι × N => π p.1 p.2)
    (hw : ∀ a, (M (some a)).IsTube f (fun y => A (π a.1 y)) (fun y => c (π a.1 y)) (χ a) (τ a)
      (w a))
    (hw' : ∀ r, (M' r).IsTube f (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) (χ' r) (τ' r) (w' r))
    (h1 : ∀ a y, φ' ⟨a, 0⟩ (χ' _ 1 y) = φ none (φ₁ 1 (π a y)))
    (h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ (χ' _ (-1) y) = φ none (φ₁ (-1) (π a y)))
    (h3 : ∀ a p y, φ' ⟨a, p.castSucc⟩ (χ' _ (-1) y) = φ (some ⟨a, p⟩) (χ _ 1 y))
    (h4 : ∀ a p y, φ' ⟨a, p.succ⟩ (χ' _ 1 y) = φ (some ⟨a, p⟩) (χ _ (-1) y))
    (hX : X.IsConnected) (h : (M none).IsRest f₁ A c φ₁ X Ψ g ε) (hZ : L.IsUnion R Z i k T)
    (hE : ∀ a, Piece.IsPart (E a)) (hEd : Pairwise (Disjoint on fun a => range (E a)))
    (hΨ : ∀ t a y, Ψ (t, π a y) = E a (Φ (t, y)))
    {l : ∀ a, List (Place (M a).toPiece)} {l₀ l₁ : List (Place X.toPiece)}
    (hl : ∀ a, ∃ p, l (some a) = [p] ∧ p.region = w a '' {p | p.1 ∈ Ioo (-1) 1} ∧
      ∀ t y, p.toFun (w a (t, y)) = conj (K.plane (Φ (t, y))) + 1)
    (hl' : ∀ p ∈ l none, p.region ⊆ {x | (M none).neckTime x < 1 / 2})
    (hl₁ : List.Forall₂ (Place.IsImage g) (l none) l₁)
    (hl₀ : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l₀ l₁)
    (hs : IsSeparated l₀) (hlE : ∀ p ∈ l₀, ∀ a, Disjoint p.zeros (range (E a))) :
    Z.IsConnected ∧ ∃ (n : Option (Σ a, Fin (m a)) → List (Place Z.toPiece))
      (n₀ : List (Place Z.toPiece)),
      (∀ a, List.Forall₂ (Place.IsImage fun x => i (jL a x)) (l a) (n a)) ∧
      (n₀ : Multiset (Place Z.toPiece)) = ∑ a, (n a : Multiset (Place Z.toPiece)) ∧
      IsSeparated n₀ ∧ number X (K.allPlaces hE m ++ l₀) = ε * number Z n₀ := by
  classical
  obtain ⟨hZc, F, hF, hFs, hFn, hFg, hFw⟩ :=
    TwistedHalf.IsSum.exists_number_rest hL hR hπ
      (hπb.comp (Equiv.sigmaEquivProd ι N).bijective) hw hw' h1 h2 h3 h4 hX h hZ
  have hN : ∀ a, ∀ p ∈ l a, p.region ⊆ {x | (M a).neckTime x < 1 / 2}
    | none => hl'
    | some a => fun p hp => by
      obtain ⟨q, hq, hqr, -⟩ := hl a
      obtain rfl := List.mem_singleton.1 (hq ▸ hp)
      rw [hqr]
      rintro _ ⟨p, hp, rfl⟩
      have h5 := abs_lt.2 hp
      rw [mem_ofPred_eq, (hw a).neckTime_coord, lineEndTime_lt_iff (by norm_num)]
      linarith
  obtain ⟨σ, hσ⟩ := hZ.exists_isLongNeck
  have hT := hZ.one_le
  have hi : ∀ a, Piece.IsPartOn (X := (M a).toPiece) (Y := Z.toPiece) (fun x => i (jL a x))
      {x | (M a).neckTime x < 1 / 2} := fun a =>
    (IsLongNeck.isPartOn (L := L.toPiece) (X := Z.toPiece) hσ (le_refl 0)).comp
      ((Piece.isPartOn_univ.2 (hL.isEmbedding a).isPart).mono
        (isOpen_lt (M a).isNeckTimeFunction.contMDiff.continuous continuous_const)
        (fun g x hx => ((M a).isNeckTimeFunction.smul g x).trans_lt hx) fun _ _ => trivial)
      fun x (hx : (M a).neckTime x < 1 / 2) => show L.neckTime (jL a x) < 2 * T - 0 by
        rw [hL.neckTime_eq]
        linarith
  -- the surfaces in the union
  obtain ⟨n', hn'⟩ := Place.exists_forall₂_isImage (hi none) (hN none)
  have h5 : ∀ a, ∃ p : Place Z.toPiece, List.Forall₂ (Place.IsImage fun x => i (jL (some a) x))
      (l (some a)) [p] ∧ (p.map hF).IsInTube Φ (E a.1) := fun a => by
    obtain ⟨q, hq, hqr, hqw⟩ := hl a
    obtain ⟨p, hp⟩ := Place.exists_isImage (hi (some a)) (hN (some a) q (by simp [hq]))
    have h5 := Place.isImage_map hF p
    have h6 : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, F (i (jL (some a) (w a (t, y)))) =
        E a.1 (Φ (2 / (2 * m a.1 * (T + 2) + 1) *
          (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), y)) := fun t ht y =>
      (hFw a t y ((abs_lt.2 ht).trans (by linarith))).trans (hΨ _ _ _)
    have h7 : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, w a (t, y) ∈ q.region := fun t ht y =>
      hqr.superset ⟨(t, y), ht, rfl⟩
    refine ⟨p, hq ▸ .cons hp .nil, fun t => 2 / (2 * m a.1 * (T + 2) + 1) *
      (chainTime (m a.1) (T + 2) (2 * a.2 + 1) + t), 2 / (2 * m a.1 * (T + 2) + 1), ?_, ?_, ?_,
      fun t ht y => ?_⟩
    · simpa using ((hasStrictDerivAt_id (0 : ℝ)).const_add _).const_mul _
    · positivity
    · refine (h5.region_eq.trans (congrArg (F '' ·) (hp.region_eq.trans (congrArg _ hqr)))).trans
        (Subset.antisymm ?_ ?_)
      · rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        exact ⟨p, hp, (h6 p.1 hp p.2).symm⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, h6 p.1 hp p.2⟩
    · rw [← h6 t ht y, h5.apply_eq _ (hp.region_eq.superset ⟨_, h7 t ht y, rfl⟩),
        hp.apply_eq _ (h7 t ht y), hqw]
  choose p hp hpE using h5
  let n : Option (Σ a, Fin (m a)) → List (Place Z.toPiece) := fun | none => n' | some a => [p a]
  have hn : ∀ a, List.Forall₂ (Place.IsImage fun x => i (jL a x)) (l a) (n a)
    | none => hn'
    | some a => hp a
  have hW : Pairwise (Disjoint on fun a =>
      (fun x => i (jL a x)) '' {x | (M a).neckTime x < 1 / 2}) := fun a b hab => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h5 : ∀ {a} {x : (M a).toPiece}, (M a).neckTime x < 1 / 2 → jL a x ∈ i.source :=
      fun {a x} hx => hσ.left.source_eq.superset (show L.neckTime _ < 2 * T by
        rw [hL.neckTime_eq]
        linarith)
    exact hab (congrArg Sigma.fst (hL.bijective.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, y⟩)
      (i.injOn (h5 hx) (h5 hy) hxy.symm)))
  have hnW : ∀ a, ∀ p ∈ n a, p.zeros ⊆ (fun x => i (jL a x)) '' {x | (M a).neckTime x < 1 / 2} :=
    fun a => (Place.forall_zeros_iff (hn a)).2 fun p hp x hx => ⟨x, hN a p hp hx.1, rfl⟩
  let D (a : ι) : List (Place X.toPiece) := (List.ofFn fun b => p ⟨a, b⟩).map (Place.map hF)
  have hD : ∀ a, IsSeparated (D a) ∧ ∀ p ∈ D a, p.IsInTube Φ (E a) := fun a => by
    refine ⟨(IsSeparated.of_isImage hF (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ =>
      Place.isImage_map hF p))).1 (List.pairwise_ofFn.2 fun b b' hb => ?_), fun q hq => ?_⟩
    · refine (hW fun h => hb.ne ?_).mono (hnW (some ⟨a, b⟩) _ List.mem_cons_self)
        (hnW (some ⟨a, b'⟩) _ List.mem_cons_self)
      simpa using h
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hq'
      exact hpE ⟨a, b⟩
  have h6 := hK.number_allPlaces_eq isInvariant_number hX hE hEd hD hs hlE
  have hDE : ∀ a, ∀ p ∈ D a, p.zeros ⊆ range (E a) := fun a p hp => by
    obtain ⟨r, -, h⟩ := hK.exists_isPoint (hE a) ((hD a).2 p hp)
    rw [h.zeros_eq]
    exact fun x hx => image_subset_range _ _ hx.1
  have h7 : IsSeparated (Finset.univ.toList.flatMap D ++ l₀) := by
    refine List.pairwise_append.2 ⟨isSeparated_flatMap (Finset.nodup_toList _) hEd
      (fun a => (hD a).1) hDE, hs, fun p hp p' hp' => ?_⟩
    obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 hp
    exact ((hlE p' hp' a).mono_right (hDE a p hp)).symm
  obtain ⟨h8, h9⟩ := isInvariant_number.append_congr hX hl₀ h7
  have h10 : List.Forall₂ (Place.IsImage F)
      ((Finset.univ.toList.flatMap fun a => List.ofFn fun b => p ⟨a, b⟩) ++ n')
      (Finset.univ.toList.flatMap D ++ l₁) := by
    refine List.rel_append ?_ (Place.forall₂_isImage_of_comp hn' hl₁ fun p hp x hx =>
      hFg x (hl' p hp hx))
    rw [← List.map_flatMap]
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hF p)
  have h11 := (IsSeparated.of_isImage hF h10).2 h8
  refine ⟨hZc, n, _, hn, ?_, h11, ?_⟩
  · have h12 : ∀ {m : ℕ} (g : Fin m → Place Z.toPiece),
        (List.ofFn g : Multiset (Place Z.toPiece)) = ∑ r, ({g r} : Multiset (Place Z.toPiece)) :=
      fun g => by
        rw [← Fin.univ_val_map, ← Multiset.sum_map_singleton (Multiset.map g _), Multiset.map_map]
        rfl
    rw [← Multiset.coe_add, ← Multiset.coe_bind, Finset.coe_toList, Fintype.sum_option,
      Fintype.sum_sigma, add_comm]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => h12 _)
  · rw [← hFn _ _ h11 h10, ← h9, ← h6]
    simp [D]

end FurtherProofs.PropertyP
