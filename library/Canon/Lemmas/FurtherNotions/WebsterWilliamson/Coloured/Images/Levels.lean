import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ColumnWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Correspondences

/-!
# Correspondences between the pieces of the weight filtration

For a level of every letter of a coloured diagram, the quotient stack of a web has a map to the one
of the diagram, and closed parts where the first columns of the square blocks vanish. If the levels
of one letter are neighbours, then there is a correspondence, which is a quotient stack over both.
The correspondences of two letters commute.

## Main definitions

* `FurtherNotions.WebsterWilliamson.kernelOver k hκ σ A`: the quotient stack for the levels `A`.
* `FurtherNotions.WebsterWilliamson.IsStep σ t n A B`: the level of the letter `t` changes by one.
* `FurtherNotions.WebsterWilliamson.levelCorrespondence`: the correspondence.
* `FurtherNotions.WebsterWilliamson.levelSquare`: the correspondences of two letters.
-/

open WebsterWilliamson QuotientStack Web

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {k : Type}
  [CommRing k]

/-- Entries of matrices have no common zero, if some of them have none. -/
theorem mem_nonzeroPart_of_mem {U V V' : Web N} (g : U.Hom V) (g' : U.Hom V')
    {E : V.Vertex → Set (Fin N × Fin N)} (hE : V.IsBlockUnion E)
    {E' : V'.Vertex → Set (Fin N × Fin N)} (hE' : V'.IsBlockUnion E')
    (h : ∀ a, ∀ p ∈ E a, ∃ a', g'.vertex a' = g.vertex a ∧ p ∈ E' a') {A : Type} [CommRing A]
    [Algebra k A] {x : (U.stack k).Points A}
    (hx : (g.map k).onPoints x ∈ (nonzeroPart hE k).1 A) :
    (g'.map k).onPoints x ∈ (nonzeroPart hE' k).1 A := by
  refine top_le_iff.1 (Eq.trans_le (b := entryIdeal E ((g.map k).onPoints x)) (Eq.symm hx)
    (Ideal.span_mono ?_))
  rintro _ ⟨a, p, hp, rfl⟩
  obtain ⟨a', ha, hp'⟩ := h a p hp
  refine ⟨a', p, hp', ?_⟩
  change (U.points A x (g'.vertex a')).1.1 p.1 p.2 = (U.points A x (g.vertex a)).1.1 p.1 p.2
  rw [ha]

/-- The entries in the first columns for a larger level. -/
theorem kernelEntries_mono {I J : ι → ℕ} (h : I ≤ J) (a : W.Vertex) :
    kernelEntries κ I a ⊆ kernelEntries κ J a := by
  rintro _ ⟨t, ht, hi, j, hj, hj'⟩
  exact ⟨t, ht, hi, j, hj.trans_le (h t), hj'⟩

/-- The level of a letter changes by one, in the direction of its sign. -/
structure IsStep (σ : ι → ℤˣ) (t : ι) (n : Fin (m t)) (A B : ι → ℕ) : Prop where
  eq_or : σ t = 1 ∧ A t = n ∧ B t = n + 1 ∨ σ t = -1 ∧ A t = n + 1 ∧ B t = n
  eq_of_ne : ∀ s ≠ t, A s = B s

section Step

variable {σ : ι → ℤˣ} {t : ι} {n : Fin (m t)} {A B : ι → ℕ} (h : IsStep σ t n A B)

include h

/-- The levels before and after the change. -/
theorem IsStep.neighbours : A t = n ∧ B t = n + 1 ∨ A t = n + 1 ∧ B t = n :=
  h.eq_or.imp And.right And.right

/-- The levels change in the directions of the signs. -/
theorem IsStep.mul_le (s : ι) : (σ s : ℤ) * A s ≤ σ s * B s := by
  obtain rfl | hs := eq_or_ne s t
  · obtain ⟨h, hA, hB⟩ | ⟨h, hA, hB⟩ := h.eq_or <;> simp [h, hA, hB]
  · rw [h.eq_of_ne s hs]

end Step

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) (σ : ι → ℤˣ) (A B L : ι → ℕ)

variable (k)

/-- The open substack where the first columns of square blocks have no common zero, for the letters
with a given sign. -/
def levelOpen (s : ℤˣ) : OpenPart ((kernelWeb κ A).stack k) :=
  nonzeroPart (isBlockUnion_kernelEntries_of_eq_or A hκ (J := {t | σ t = s}.indicator A)
    fun t ↦ Set.indicator_eq_zero_or_self _ _ t) k

/-- The quotient stack of the web in which the first columns of square blocks are split off. The
sections on it are restricted to the closed part where these columns vanish, for letters with the
sign `1`. They have support in this closed part, for letters with the sign `-1`. -/
def kernelOver : ClosedOver (W.stack k) where
  source := (kernelWeb κ A).stack k
  map := (W.fromRefined (kernelColumns κ A)).map k
  isSmooth := W.isSmooth_fromRefined _ k
  support := levelOpen k hκ σ A (-1)
  closed := levelOpen k hκ σ A 1

variable {k σ A B L}

/-- The first columns for a larger level have no common zero, if those for a smaller one have
none. -/
theorem mem_levelOpen_of_mem {U : Web N} (g : U.Hom (kernelWeb κ A)) (g' : U.Hom (kernelWeb κ B))
    (hg : g.vertex = g'.vertex) {s : ℤˣ} (h : ∀ t, σ t = s → A t ≤ B t) {R : Type} [CommRing R]
    [Algebra k R] {x : (U.stack k).Points R}
    (hx : (g.map k).onPoints x ∈ (levelOpen k hκ σ A s).1 R) :
    (g'.map k).onPoints x ∈ (levelOpen k hκ σ B s).1 R := by
  have h₁ : ∀ (a : W.Vertex), ∀ p ∈ kernelEntries κ ({t | σ t = s}.indicator A) a,
      ∃ a' : W.Vertex, g'.vertex a' = g.vertex a ∧
        p ∈ kernelEntries κ ({t | σ t = s}.indicator B) a' := fun a p hp ↦
    ⟨a, congrFun hg.symm a, kernelEntries_mono (fun t ↦ Set.indicator_le_indicator' (h t)) a hp⟩
  exact mem_nonzeroPart_of_mem g g' _ _ h₁ hx

section Pullback

variable {V V' : Web N} {a : V.Hom (kernelWeb κ B)} (ha : (a.map k).IsSmooth)

section

variable {g : V.Hom (kernelWeb κ A)} (hg : (g.map k).IsSmooth) (hv : g.vertex = a.vertex)
  (h : (W.fromRefined (kernelColumns κ A)).comp g = (W.fromRefined (kernelColumns κ B)).comp a)
  (hσ : ∀ t, (σ t : ℤ) * A t ≤ σ t * B t)

/-- The maps to the quotient stack of another level. -/
def toKernelOver : ((kernelOver k hκ σ B).pullback ha).Hom (kernelOver k hκ σ A) :=
  ClosedOver.homOfPullback ha (Q' := kernelOver k hκ σ A) hg
    ((Web.Hom.map_comp _ _).trans ((congrArg (Web.Hom.map k) h).trans (Web.Hom.map_comp _ _).symm))
    (fun R _ _ x ↦ mem_levelOpen_of_mem hκ a g hv.symm fun t ht ↦ by simpa [ht] using hσ t)
    fun R _ _ x ↦ mem_levelOpen_of_mem hκ g a hv fun t ht ↦ by simpa [ht] using hσ t

end

section

variable {a' : V'.Hom (kernelWeb κ A)} (ha' : (a'.map k).IsSmooth) {g : V.Hom V'}
  (hg : (g.map k).IsSmooth) (hv : (a'.comp g).vertex = a.vertex)
  (h : (W.fromRefined (kernelColumns κ A)).comp (a'.comp g) =
    (W.fromRefined (kernelColumns κ B)).comp a)
  (hσ : ∀ t, (σ t : ℤ) * A t ≤ σ t * B t)

/-- The maps between quotient stacks over those of two levels. -/
def mapKernelOver : ((kernelOver k hκ σ B).pullback ha).Hom ((kernelOver k hκ σ A).pullback ha') :=
  (toKernelOver hκ ha (g := a'.comp g) (ha'.comp hg) hv h hσ).toPullback ha' hg
    (Web.Hom.map_comp a' g)

end

section

variable {a' : V'.Hom (kernelWeb κ B)} (ha' : (a'.map k).IsSmooth) {g : V.Hom V'}
  (hg : (g.map k).IsSmooth) (h : ((a'.comp g).map k).IsSmooth)

/-- The map of the quotient stacks over the one of a level. -/
def pullKernelOver :
    ((kernelOver k hκ σ B).pullback h).Hom ((kernelOver k hκ σ B).pullback ha') where
  toMap := g.map k
  isSmooth := hg
  comp_toMap := congrArg (kernelOver k hκ σ B).map.comp (Web.Hom.map_comp a' g)
  mem_support _ _ _ _ hx := hx
  mem_closed _ _ _ _ hx := hx

variable {R : Type} [CommRing R] [Algebra k R]

/-- The open part for the support is an inverse image. -/
theorem mem_support_pullKernelOver {x : (V.stack k).Points R}
    (hx : (g.map k).onPoints x ∈ ((kernelOver k hκ σ B).pullback ha').support.1 R) :
    x ∈ ((kernelOver k hκ σ B).pullback h).support.1 R :=
  hx

/-- The open part for the restriction is an inverse image. -/
theorem mem_closed_pullKernelOver {x : (V.stack k).Points R}
    (hx : x ∈ ((kernelOver k hκ σ B).pullback h).closed.1 R) :
    (g.map k).onPoints x ∈ ((kernelOver k hκ σ B).pullback ha').closed.1 R :=
  hx

end

end Pullback

/-- The map of webs to the first of two levels. -/
def fromMiddleWeb : (middleWeb κ B A).Hom (kernelWeb κ A) :=
  ((W.fromRefined (kernelColumns κ B)).comp ((kernelWeb κ B).fromRefined
    (kernelColumns (W := W) κ A))).toRefined fun _ _ _ h ↦ (middleWeb_edge_eq_iff.1 h).2

variable {t : ι} {n : Fin (m t)}

/-- The correspondence between neighbouring levels. -/
def levelCorrespondence (h : IsStep σ t n A B) :
    Correspondence (kernelOver k hκ σ A) (kernelOver k hκ σ B) where
  middle := (kernelOver k hκ σ B).pullback
    ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k)
  left := toKernelOver hκ ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k)
    (fromMiddleWeb.isSmooth_map k Function.injective_id fun _ _ _ ↦ id) rfl rfl h.mul_le
  right := (kernelOver k hκ σ B).fromPullback _
  character := (isSplit_fromMiddleWeb hκ h.neighbours h.eq_of_ne).character

variable (κ A B L) in
/-- The web in which the first columns of square blocks are split off three times. -/
abbrev totalWeb : Web N :=
  (middleWeb κ L B).refined (kernelColumns (W := W) κ A)

include hκ in
/-- The strands are cut for all levels between two. -/
theorem mem_kernelColumns_of_totalWeb {x : W.Edge} {i j : Fin N}
    (h : (totalWeb κ A B L).edge x i = (totalWeb κ A B L).edge x j) {I : ι → ℕ}
    (hI : ∀ t, I t = A t ∨ I t = L t) : i ∈ kernelColumns κ I x ↔ j ∈ kernelColumns κ I x := by
  obtain ⟨h, hA⟩ := (refinedBlocks_eq_iff _ _).1 h
  obtain e | e := kernelColumns_eq_or hκ hI x <;> rw [e]
  exacts [hA, (kernelWeb_edge_eq_iff.1 (middleWeb_edge_eq_iff.1 h).1).2]

/-- The maps to the webs for two levels. -/
def fromTotalWeb {I J : ι → ℕ} (hI : ∀ t, I t = A t ∨ I t = L t) (hJ : ∀ t, J t = A t ∨ J t = L t) :
    (totalWeb κ A B L).Hom (middleWeb κ J I) :=
  ((((W.fromRefined (kernelColumns κ L)).comp ((kernelWeb κ L).fromRefined
    (kernelColumns (W := W) κ B))).comp ((middleWeb κ L B).fromRefined
      (kernelColumns (W := W) κ A))).toRefined fun _ _ _ h ↦
        mem_kernelColumns_of_totalWeb hκ h hJ).toRefined fun _ _ _ h ↦
          mem_kernelColumns_of_totalWeb hκ h hI

variable (A B L) in
/-- The map of webs to the last level. -/
abbrev totalToLevel : (totalWeb κ A B L).Hom (kernelWeb κ L) :=
  ((kernelWeb κ L).fromRefined (kernelColumns (W := W) κ B)).comp
    ((middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A))

/-- The map to the quotient stack of the last level is smooth. -/
theorem isSmooth_totalToLevel : ((totalToLevel (κ := κ) A B L).map k).IsSmooth :=
  (totalToLevel A B L).isSmooth_map k Function.injective_id fun _ _ _ ↦ id

/-- The maps to the correspondences for two levels. -/
def fromTotalPiece {I J : ι → ℕ} (hI : ∀ t, I t = A t ∨ I t = L t) (hJ : ∀ t, J t = A t ∨ J t = L t)
    (hσ : ∀ t, (σ t : ℤ) * J t ≤ σ t * L t) :
    ((kernelOver k hκ σ L).pullback (isSmooth_totalToLevel (A := A) (B := B))).Hom
      ((kernelOver k hκ σ J).pullback
        ((kernelWeb κ J).isSmooth_fromRefined (kernelColumns (W := W) κ I) k)) :=
  mapKernelOver hκ (a := totalToLevel A B L) _
    (a' := (kernelWeb κ J).fromRefined (kernelColumns (W := W) κ I)) _
    (g := fromTotalWeb hκ hI hJ)
    ((fromTotalWeb hκ hI hJ).isSmooth_map k Function.injective_id fun _ _ _ ↦ id) rfl rfl hσ

/-- A commutative square of webs gives one of quotient stacks. -/
theorem map_comp_congr {U V V' X : Web N} (f : V.Hom X) (g : U.Hom V) (f' : V'.Hom X)
    (g' : U.Hom V') (h : f.comp g = f'.comp g') :
    (f.map k).comp (g.map k) = (f'.map k).comp (g'.map k) :=
  congrArg (Web.Hom.map k) h

section Characters

variable {U V V' X X' : Web N} {f : V.Hom X} {f' : V'.Hom X'} {x : X.Edge} {x' : X'.Edge}
  {p : Fin N} (h : f.IsSplit x p)

/-- The characters of a strand on equal edges. -/
theorem strandCharacter_congr {y y' : U.Edge} (e : y = y')
    (h : ∀ q, U.edge y q = U.edge y p → q = p) (h' : ∀ q, U.edge y' q = U.edge y' p → q = p) :
    U.strandCharacter k y p h = U.strandCharacter k y' p h' := by
  subst e
  rfl

include h in
/-- An index that is split off stays split off in finer webs. -/
theorem eq_of_edge_eq (g : U.Hom V) (q : Fin N)
    (hq : U.edge (g.edge (f.edge x)) q = U.edge (g.edge (f.edge x)) p) : q = p :=
  ((h.edge_eq_iff q p).1 (g.edge_eq _ q p hq)).resolve_right fun h ↦ h.2.1 rfl

/-- The inverse images of the characters of an index that is split off two webs. -/
theorem pullback_character_congr (h' : f'.IsSplit x' p) (g : U.Hom V) (g' : U.Hom V')
    (hx : g.edge (f.edge x) = g'.edge (f'.edge x')) :
    (h.character (k := k)).pullback (g.map k) = h'.character.pullback (g'.map k) :=
  strandCharacter_congr hx (eq_of_edge_eq h g) (eq_of_edge_eq h' g')

/-- The inverse image of the character of an index that is split off. -/
theorem pullback_character_eq (h' : f'.IsSplit x' p) (g : V'.Hom V)
    (hx : g.edge (f.edge x) = f'.edge x') :
    (h.character (k := k)).pullback (g.map k) = h'.character :=
  strandCharacter_congr hx (eq_of_edge_eq h g) _

end Characters

variable {s : ι} {n' : Fin (m s)} {B' : ι → ℕ}

/-- The level between two others has their values. -/
theorem IsStep.eq_or_eq (hst : s ≠ t) (h₁ : IsStep σ t n A B) (h₁' : IsStep σ s n' B L) (r : ι) :
    B r = A r ∨ B r = L r := by
  obtain rfl | hr := eq_or_ne r t
  exacts [.inr (h₁'.eq_of_ne _ hst.symm), .inl (h₁.eq_of_ne r hr).symm]

variable (hst : s ≠ t) (h₁ : IsStep σ t n A B)
  (h₁' : IsStep σ s n' B L) (h₂ : IsStep σ s n' A B') (h₂' : IsStep σ t n B' L)

/-- The correspondences for two letters commute. -/
def levelSquare : Correspondence.Square (levelCorrespondence (k := k) hκ h₁)
    (levelCorrespondence hκ h₁') (levelCorrespondence hκ h₂) (levelCorrespondence hκ h₂') where
  total := (kernelOver k hκ σ L).pullback (isSmooth_totalToLevel (A := A) (B := B))
  first₁ := fromTotalPiece hκ (fun _ ↦ .inl rfl) (h₁.eq_or_eq hst h₁') h₁'.mul_le
  second₁ := pullKernelOver hκ (a' := (kernelWeb κ L).fromRefined (kernelColumns (W := W) κ B))
    (isSmooth_fromRefined _ _ k) (g := (middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A))
      (isSmooth_fromRefined _ _ k) isSmooth_totalToLevel
  first₂ := fromTotalPiece hκ (fun _ ↦ .inl rfl) (h₂.eq_or_eq hst.symm h₂') h₂'.mul_le
  second₂ := fromTotalPiece hκ (h₂.eq_or_eq hst.symm h₂') (fun _ ↦ .inr rfl) fun _ ↦ le_rfl
  left_eq := map_comp_congr fromMiddleWeb (fromTotalWeb hκ _ _) fromMiddleWeb
    (fromTotalWeb hκ _ _) rfl
  middle_eq₁ := map_comp_congr fromMiddleWeb
    ((middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A)) ((kernelWeb κ B).fromRefined _)
      (fromTotalWeb hκ _ _) rfl
  middle_eq₂ := map_comp_congr fromMiddleWeb (fromTotalWeb hκ _ _) ((kernelWeb κ B').fromRefined _)
      (fromTotalWeb hκ _ _) rfl
  right_eq := map_comp_congr ((kernelWeb κ L).fromRefined _) (fromTotalWeb hκ _ _)
    ((kernelWeb κ L).fromRefined _) ((middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A)) rfl
  character_eq := pullback_character_congr
    (isSplit_fromMiddleWeb hκ h₂'.neighbours h₂'.eq_of_ne)
    (isSplit_fromMiddleWeb hκ h₁.neighbours h₁.eq_of_ne)
    (fromTotalWeb hκ _ _) (fromTotalWeb hκ _ _) rfl
  character_eq' := pullback_character_congr
    (isSplit_fromMiddleWeb hκ h₂.neighbours h₂.eq_of_ne)
    (isSplit_fromMiddleWeb hκ h₁'.neighbours h₁'.eq_of_ne)
    (fromTotalWeb hκ _ _) ((middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A)) rfl

end FurtherNotions.WebsterWilliamson
