import Canon.Lemmas.LanglandsTheory.LevelFibre.LevelChains
import Canon.Lemmas.LanglandsSpectral.HK.Family.DeformationFixing
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartLevels

/-!
# Extension from the increasing chains and a boundary

Let `p` be a coCartesian fibration and `w` a map to its base.  Marked sections over a space times
the chains of triples ordered by middle levels, coCartesian where the level stays, extend from
the increasing chains together with any of the faces.  They extend from the increasing chains to
all chains along the move to the lowest triples, and to the faces by induction on the number of
levels, so they extend from the increasing chains and the faces by cancellation.

## Main results

* `LanglandsTheory.LevelFibre.extendsFixing_levelChains`
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open LanglandsSpectral (LevelTriple tripleMap atTime ExtendsFixing)

noncomputable section

namespace LanglandsTheory.LevelFibre

variable {X S K : SSet.{w}} {p : X ⟶ S} (v : K ⟶ S) {n m : ℕ}

/-- The chains of triples with parameters in a space. -/
abbrev chainSpace (K : SSet.{w}) (n : ℕ) : SSet.{w} := K ⊗ levelChains n

/-- They lie over the base by the parameters. -/
abbrev chainBase (n : ℕ) : chainSpace K n ⟶ S := fst _ _ ≫ v

/-- The edges along which the middle level is constant. -/
def constantEdges (K : SSet.{w}) (n : ℕ) : Set ((chainSpace K n) _⦋1⦌) :=
  {e | middle (tripleAt e.2 0) = middle (tripleAt e.2 1)}

/-- The increasing chains with parameters. -/
def increasing (K : SSet.{w}) (n : ℕ) : (chainSpace K n).Subcomplex :=
  (ascending n).preimage (snd _ _)

/-- The chains with levels in a member of a family of sets. -/
def faces (K : SSet.{w}) (n : ℕ) (𝒜 : Set (Finset (Fin (n + 1)))) :
    (chainSpace K n).Subcomplex where
  obj d := {x | ∃ A ∈ 𝒜, x.2 ∈ (chainsWithin n A).obj d}
  map θ _ := fun ⟨A, hA, hx⟩ => ⟨A, hA, (chainsWithin n A).map θ hx⟩

/-- The sets that leave out a level. -/
def properSets (n : ℕ) : Set (Finset (Fin (n + 1))) := {A | A.Nonempty ∧ A.card ≤ n}

/-- The levels of a chain lie in the meet of two sets when they lie in both. -/
theorem mem_chainsWithin_inter {A B : Finset (Fin (n + 1))} {d : SimplexCategoryᵒᵖ}
    {c : (levelChains.{w} n).obj d} (hA : c ∈ (chainsWithin n A).obj d)
    (hB : c ∈ (chainsWithin n B).obj d) : c ∈ (chainsWithin n (A ∩ B)).obj d := fun i =>
  ⟨Finset.mem_inter.2 ⟨(hA i).1, (hB i).1⟩, Finset.mem_inter.2 ⟨(hA i).2.1, (hB i).2.1⟩,
    Finset.mem_inter.2 ⟨(hA i).2.2, (hB i).2.2⟩⟩

/-- The levels of an image chain lie in a set when those of the chain lie in its preimage. -/
theorem mapChains_mem_chainsWithin {θ : Fin (m + 1) →o Fin (n + 1)} {B : Finset (Fin (n + 1))}
    {d : SimplexCategoryᵒᵖ} {c : (levelChains.{w} m).obj d} :
    (mapChains θ).app d c ∈ (chainsWithin n B).obj d ↔
      c ∈ (chainsWithin m (Finset.univ.filter fun i => θ i ∈ B)).obj d :=
  forall_congr' fun _ => and_congr (by simp; rfl) (and_congr (by simp; rfl) (by simp; rfl))

/-- **Extension to all chains from the increasing ones.** -/
theorem extendsFixing_increasing_top [Quasicategory S] (hp : IsCoCartesianFibration p) :
    ExtendsFixing p (chainBase v n) (constantEdges K n) (Subcomplex.isInitialBot.to X)
      (increasing K n) ⊤ := by
  let h : (Δ[1] : SSet.{w}) ⊗ chainSpace K n ⟶ chainSpace K n :=
    lift (snd _ _ ≫ fst _ _)
      ((Δ[1] : SSet.{w}) ◁ snd K _ ≫ switchChains lowest id middle_lowest fun _ => rfl)
  refine ExtendsFixing.of_deformation hp _ bot_le h ?_ ?_ ?_ (fun c => ?_) fun e he => ?_
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext rfl (levelChains_ext fun i => ?_)
    exact tripleAt_switchChains_one (f := lowest) (g := id) (hf := middle_lowest)
      (hg := fun _ => rfl) x.2 i
  · rintro d _ ⟨x, rfl⟩ i i' hi
    have e := tripleAt_switchChains_zero (f := lowest (n := n)) (g := id) (hf := middle_lowest)
      (hg := fun _ => rfl) x.2
    exact (e i).le.trans ((lowest_le_lowest (x.2.down.2 hi)).trans (e i').ge)
  · rintro d _ ⟨x, rfl⟩
    exact switchChains_lowest_mem (x.1, x.2.1.2) x.2.2
  · change middle (if _ then _ else _) = middle (if _ then _ else _)
    split_ifs <;> simp only [middle_lowest, id_eq] <;> rfl
  · change middle (tripleAt ((atTime 0 _ ≫ switchChains lowest id middle_lowest
      fun _ => rfl).app _ e.2) 0) = middle (tripleAt ((atTime 0 _ ≫ switchChains lowest id
      middle_lowest fun _ => rfl).app _ e.2) 1)
    rw [tripleAt_switchChains_zero, tripleAt_switchChains_zero, middle_lowest, middle_lowest]
    exact he

/-- A family of nonempty proper sets of levels that contains their nonempty subsets. -/
structure IsFaceFamily (𝒜 : Finset (Finset (Fin (n + 1)))) : Prop where
  /-- The members are nonempty and proper. -/
  proper : ∀ A ∈ 𝒜, A ∈ properSets n
  /-- Nonempty subsets of members are members. -/
  subset : ∀ A ∈ 𝒜, ∀ B ⊆ A, B.Nonempty → B ∈ 𝒜

/-- Sections extend from the increasing chains to a face family, when they extend to all chains
from the increasing ones and the proper faces in smaller simplices. -/
theorem extendsFixing_faces
    (ih : ∀ m < n, ExtendsFixing p (chainBase v m) (constantEdges K m)
      (Subcomplex.isInitialBot.to X) (increasing K m ⊔ faces K m (properSets m)) ⊤)
    (𝒜 : Finset (Finset (Fin (n + 1)))) (h𝒜 : IsFaceFamily 𝒜) :
    ExtendsFixing p (chainBase v n) (constantEdges K n) (Subcomplex.isInitialBot.to X)
      (increasing K n) (increasing K n ⊔ faces K n ↑𝒜) := by
  induction hc : 𝒜.card generalizing 𝒜 with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hc
    have he : faces K n ↑(∅ : Finset (Finset (Fin (n + 1)))) = ⊥ := by
      refine le_bot_iff.1 ?_
      rintro d x ⟨A, hA, -⟩
      exact absurd hA (Finset.notMem_empty A)
    rw [he, sup_bot_eq]
    exact ⟨bot_le, le_rfl, fun T T' f hf _ => ⟨Subcomplex.homOfLE
      (fun _ _ hx => MarkedPair.mem_rim.2 ⟨hx, Or.inr hx⟩) ≫ f, hf.of_le _, fun _ _ _ => rfl⟩⟩
  | succ c ihc =>
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image 𝒜 Finset.card
      (Finset.card_pos.1 (by omega))
    let ℬ := 𝒜.erase A
    have hℬ : IsFaceFamily ℬ := by
      refine ⟨fun B hB => h𝒜.proper B (Finset.mem_of_mem_erase hB), fun B hB B' hB' hne =>
        Finset.mem_erase.2 ⟨?_, h𝒜.subset B (Finset.mem_of_mem_erase hB) B' hB' hne⟩⟩
      rintro rfl
      obtain ⟨hBA, hB⟩ := Finset.mem_erase.1 hB
      exact hBA (Finset.eq_of_subset_of_card_le hB' (hmax B hB)).symm
    refine (ihc ℬ hℬ (by rw [Finset.card_erase_of_mem hA]; omega)).trans ?_
    obtain ⟨j, θ, hθ, hr⟩ := LanglandsSpectral.exists_orderHom_range_eq (h𝒜.proper A hA).1
    have hj : j < n := by
      have h : Finset.univ.image θ = A :=
        Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr])
      have := (h𝒜.proper A hA).2
      rw [← h, Finset.card_image_of_injective _ hθ, Finset.card_univ, Fintype.card_fin] at this
      omega
    let φ : chainSpace K j ⟶ chainSpace K n := K ◁ mapChains θ
    have hφ : ∀ d, Function.Injective (φ.app d) := fun d x y h =>
      Prod.ext (congrArg (fun z => z.1) h) (mapChains_app_injective hθ d
        (congrArg (fun z => z.2) h))
    have hall : faces K n {A} = (⊤ : (chainSpace K j).Subcomplex).image φ := by
      refine Subfunctor.ext (funext fun d => Set.ext fun x => ⟨?_, ?_⟩)
      · rintro ⟨_, rfl, hx⟩
        obtain ⟨e, he⟩ := exists_mapChains_eq hθ hr.ge hx
        exact ⟨(x.1, e), Set.mem_univ _, Prod.ext rfl he⟩
      · rintro ⟨y, -, rfl⟩
        refine ⟨A, rfl, mapChains_mem_chainsWithin.2 fun i => ?_⟩
        have hmem : ∀ l, l ∈ Finset.univ.filter fun i => θ i ∈ A := fun l =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.le ⟨l, rfl⟩⟩
        exact ⟨hmem _, hmem _, hmem _⟩
    have hmeet : (increasing K n ⊔ faces K n ↑ℬ) ⊓ faces K n {A} =
        (increasing K j ⊔ faces K j (properSets j)).image φ := by
      rw [hall]
      refine Subfunctor.ext (funext fun d => Set.ext fun x => ⟨?_, ?_⟩)
      · rintro ⟨hx, y, -, rfl⟩
        refine ⟨y, ?_, rfl⟩
        rcases hx with hx | ⟨B, hB, hx⟩
        · exact Or.inl fun i i' h => le_of_tripleMap_le hθ (hx h)
        · let B' := Finset.univ.filter fun i => θ i ∈ B
          have hy : y.2 ∈ (chainsWithin j B').obj d := mapChains_mem_chainsWithin.1 hx
          refine Or.inr ⟨B', ⟨⟨_, (hy 0).1⟩, ?_⟩, hy⟩
          by_contra hcard
          obtain ⟨hBA, hB⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hB)
          refine hBA (Finset.eq_of_subset_of_card_le (fun l hl => ?_) (hmax B hB)).symm
          obtain ⟨i, rfl⟩ := hr.ge (Finset.mem_coe.2 hl)
          have hall' : B' = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm
            (Finset.card_le_univ _) (by rw [Fintype.card_fin]; omega))
          exact (Finset.mem_filter.1 (hall'.ge (Finset.mem_univ i))).2
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, y, Set.mem_univ _, rfl⟩
        rcases hy with hy | ⟨B', ⟨hne, hcard⟩, hy⟩
        · exact Or.inl fun i i' h => (tripleMap θ).monotone (hy h)
        · have hsub : B'.image θ ⊆ A := fun l hl => by
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
            exact hr.le ⟨i, rfl⟩
          refine Or.inr ⟨B'.image θ, Finset.mem_erase.2 ⟨fun e => ?_,
            h𝒜.subset A hA _ hsub (hne.image θ)⟩, mapChains_mem_chainsWithin.2 fun i => ?_⟩
          · have h : A.card = j + 1 := by
              rw [← Fintype.card_fin (j + 1), ← Finset.card_univ,
                ← Finset.card_image_of_injective _ hθ]
              exact congrArg Finset.card (Finset.coe_injective
                (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr]))
            rw [← e, Finset.card_image_of_injective _ hθ] at h
            omega
          · have hmem : ∀ {l}, l ∈ B' → l ∈ Finset.univ.filter fun i => θ i ∈ B'.image θ :=
              fun hl => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem θ hl⟩
            exact ⟨hmem (hy i).1, hmem (hy i).2.1, hmem (hy i).2.2⟩
    have hunion : increasing K n ⊔ faces K n ↑ℬ ⊔ faces K n {A} =
        increasing K n ⊔ faces K n ↑𝒜 := by
      rw [sup_assoc]
      congr 1
      refine Subfunctor.ext (funext fun d => Set.ext fun x => ⟨?_, ?_⟩)
      · rintro (⟨B, hB, hx⟩ | ⟨B, hB, hx⟩)
        · exact ⟨B, Finset.mem_of_mem_erase hB, hx⟩
        · exact ⟨B, Finset.mem_coe.2 (Set.mem_singleton_iff.1 hB ▸ hA), hx⟩
      · rintro ⟨B, hB, hx⟩
        rcases eq_or_ne B A with rfl | h
        · exact Or.inr ⟨B, rfl, hx⟩
        · exact Or.inl ⟨B, Finset.mem_erase.2 ⟨h, hB⟩, hx⟩
    rw [← hunion]
    refine ExtendsFixing.sup ?_
    rw [hmeet, hall]
    refine ExtendsFixing.image_of_injective φ ?_ hφ (fun e => ?_) bot_le ?_ (ih j hj)
    rotate_left 2
    · exact fun _ _ hx => False.elim hx
    · exact whiskerLeft_fst_assoc _ _ _
    · exact ⟨fun h => congrArg θ h, fun h => hθ h⟩

/-- **Extension from the increasing chains and the proper faces to all chains.** -/
theorem extendsFixing_levelChains [Quasicategory S] (hp : IsCoCartesianFibration p) (n : ℕ) :
    ExtendsFixing p (chainBase v n) (constantEdges K n) (Subcomplex.isInitialBot.to X)
      (increasing K n ⊔ faces K n (properSets n)) ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let 𝒜 : Finset (Finset (Fin (n + 1))) :=
      Finset.univ.filter fun A => A.Nonempty ∧ A.card ≤ n
    have h𝒜 : IsFaceFamily 𝒜 :=
      ⟨fun A hA => (Finset.mem_filter.1 hA).2, fun A hA B hB hne => Finset.mem_filter.2
        ⟨Finset.mem_univ _, hne,
          (Finset.card_le_card hB).trans (Finset.mem_filter.1 hA).2.2⟩⟩
    have he : (↑𝒜 : Set (Finset (Fin (n + 1)))) = properSets n :=
      Set.ext fun A => by simp [𝒜, properSets]
    have h := extendsFixing_faces v ih 𝒜 h𝒜
    rw [he] at h
    exact h.cancel hp (extendsFixing_increasing_top v hp) le_top

end LanglandsTheory.LevelFibre

end
