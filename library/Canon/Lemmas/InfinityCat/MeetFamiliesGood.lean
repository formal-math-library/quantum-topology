import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.MeetFamiliesDelta
import Canon.Lemmas.InfinityCat.SiftedDirected

/-!
# Colimits and the tensor product in the monoidal infinity-category of a lattice

Let `L` be a complete lattice and `p : V ⟶ NDelta 1` the monoidal infinity-category of `L`
with the meet as tensor product, a pullback along the nerve of the cut functor of the nerve of
the finite families of elements of `L`.  Its underlying infinity-category, the nerve of `L`,
has the colimits of every shape, the least upper bounds.  A tensor product of `p` preserves
the colimits of a shape `K` exactly when the meet carries the least upper bound of the
vertices of every diagram of shape `K` in the pairs of elements of `L` to the least upper
bound of the meets.

* When `L` is a frame and `K` is sifted this holds: the vertices of the diagram are directed,
  and in a frame the meet of two least upper bounds of a directed family of pairs is the
  least upper bound of the meets.
* It fails for the shape of the nerve of the natural numbers, which is sifted, as soon as the
  meet with one element does not commute with the least upper bound of one increasing
  sequence, as for the filters on the natural numbers.
* It fails for the shape of the horn `Λ[2, 0]`, two edges out of one vertex, as soon as the
  least element of `L` is not the greatest: the pairs `(⊥, ⊥)`, `(⊤, ⊥)` and `(⊥, ⊤)` have
  least upper bound `(⊤, ⊤)`, and all three meets are `⊥`.

The results are stated for the pullbacks along any map `g : NDelta 1 ⟶ NFin` that cuts `[2]`
into two points (`InfinityCat.NDelta.CutsTwo`), as the nerve of the cut functor does.

## Main results

* `InfinityCat.OrderPair.isLUB_inf_of_directed`: in a frame, the meet of the components of
  the least upper bound of a directed family of pairs is the least upper bound of the meets.
* `InfinityCat.MeetFam.hasColimitsOfShape_deltaUnderlying`: for a complete lattice, the
  underlying infinity-category has the colimits of every shape.
* `InfinityCat.MeetFam.preservesColimitsOfShape_iff_of_isMonoidalProduct`: the tensor
  products preserve the colimits of a shape exactly when the meet preserves the least upper
  bounds of the diagrams of that shape.
* `InfinityCat.MeetFam.preservesColimitsOfShape_of_isSifted`: for a frame, the tensor products
  preserve the colimits of every sifted shape.
* `InfinityCat.MeetFam.not_preservesColimitsOfShape_nerve_nat`,
  `InfinityCat.MeetFam.not_preservesColimitsOfShape_horn`: the two failures.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- An element `a` of a preorder below two others `b` and `c` gives a map from the horn
`Λ[2, 0]` to the nerve that sends the vertices `0`, `1` and `2` to `a`, `b` and `c`. -/
theorem exists_horn_two_zero_nerve {P : Type w} [Preorder P] (a b c : P) (hab : a ≤ b)
    (hac : a ≤ c) :
    ∃ σ₀ : (Λ[2, 0] : SSet.{w}) ⟶ nerve P,
      ∀ k : Fin 3, σ₀.app _ (hornVertex 0 0 k) = nerveEquiv.symm (![a, b, c] k) := by
  let f : (Λ[2, 0] : SSet.{w}) _⦋0⦌ → P := fun v => ![a, b, c] (stdSimplex.obj₀Equiv v.1)
  have cases : ∀ x y : Fin 3, x ≤ y →
      x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by decide
  have hf : ∀ e : (Λ[2, 0] : SSet.{w}) _⦋1⦌,
      f ((Λ[2, 0] : SSet.{w}).δ 1 e) ≤ f ((Λ[2, 0] : SSet.{w}).δ 0 e) := by
    intro e
    change ![a, b, c] (e.1 0) ≤ ![a, b, c] (e.1 1)
    obtain h | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ :=
      cases (e.1 0) (e.1 1) (stdSimplex.monotone_apply e.1 (show (0 : Fin 2) ≤ 1 by decide))
    · rw [h]
    · rw [h0, h1]
      exact hab
    · rw [h0, h1]
      exact hac
    · refine absurd ?_ ((mem_horn_iff _ _).1 e.2)
      rw [Set.eq_univ_iff_forall]
      have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      intro k
      obtain rfl | rfl | rfl := h3 k
      · exact Or.inr rfl
      · exact Or.inl ⟨0, h0⟩
      · exact Or.inl ⟨1, h1⟩
  refine ⟨nerveHomMk f hf, fun k => (nerveHomMk_app_zero f hf _).trans ?_⟩
  dsimp only [f, hornVertex]
  rw [Equiv.apply_symm_apply]

namespace OrderPair

variable {L : Type w} {ι : Type*}

/-- A pair is a least upper bound of a family of pairs of elements of a complete lattice
exactly when its components are the least upper bounds of the components. -/
theorem isLUB_range_iff [CompleteLattice L] (f : ι → OrderPair L) (x : OrderPair L) :
    IsLUB (Set.range f) x ↔ x.fst = ⨆ i, (f i).fst ∧ x.snd = ⨆ i, (f i).snd := by
  constructor
  · intro hx
    have hub : (⟨⨆ i, (f i).fst, ⨆ i, (f i).snd⟩ : OrderPair L) ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨le_iSup (fun i => (f i).fst) i, le_iSup (fun i => (f i).snd) i⟩
    exact ⟨le_antisymm (hx.2 hub).1 (iSup_le fun i => (hx.1 ⟨i, rfl⟩).1),
      le_antisymm (hx.2 hub).2 (iSup_le fun i => (hx.1 ⟨i, rfl⟩).2)⟩
  · rintro ⟨h₁, h₂⟩
    constructor
    · rintro _ ⟨i, rfl⟩
      exact ⟨h₁ ▸ le_iSup (fun i => (f i).fst) i, h₂ ▸ le_iSup (fun i => (f i).snd) i⟩
    · intro y hy
      exact ⟨h₁ ▸ iSup_le fun i => (hy ⟨i, rfl⟩).1, h₂ ▸ iSup_le fun i => (hy ⟨i, rfl⟩).2⟩

/-- In a frame, the meet of the two components of a least upper bound of a directed family of
pairs is the least upper bound of the meets of the components of its members. -/
theorem isLUB_inf_of_directed [Order.Frame L] (f : ι → OrderPair L)
    (hf : ∀ a b, ∃ j, f a ≤ f j ∧ f b ≤ f j) {x : OrderPair L} (hx : IsLUB (Set.range f) x) :
    IsLUB (Set.range fun i => (f i).fst ⊓ (f i).snd) (x.fst ⊓ x.snd) := by
  obtain ⟨h₁, h₂⟩ := (isLUB_range_iff f x).1 hx
  have h : x.fst ⊓ x.snd = ⨆ i, (f i).fst ⊓ (f i).snd := by
    rw [h₁, h₂, iSup_inf_iSup]
    refine le_antisymm (iSup_le fun ab => ?_) (iSup_le fun i => ?_)
    · obtain ⟨j, ha, hb⟩ := hf ab.1 ab.2
      exact le_iSup_of_le j (inf_le_inf ha.1 hb.2)
    · exact le_iSup_of_le (i, i) le_rfl
  rw [h]
  exact isLUB_iSup

end OrderPair

namespace MeetFam

variable {L : Type w} {V : SSet.{w}} {g : NDelta.{w} 1 ⟶ NFin.{w}}

/-- For a complete lattice `L`, the underlying infinity-category of a pullback of the nerve of
the finite families of elements of `L`, along a map that sends `[1]` to `{*, 1}`, has the
colimits of every shape. -/
theorem hasColimitsOfShape_deltaUnderlying [CompleteLattice L] {t : V ⟶ nerve (MeetFam L)}
    {p : V ⟶ NDelta.{w} 1} (sq : IsPullback t p (proj L) g)
    (hc : g.app _ (NDelta.corolla 1) = NFin.pt 1) (K : SSet.{w}) :
    HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{w}) :=
  HasColimitsOfShape.of_iso (deltaIso sq hc).symm ((hasColimitsOfShape_nerve_iff K).2 fun q =>
    ⟨⨆ k : K _⦋0⦌, nerveEquiv (q.app _ k), isLUB_iSup⟩)

section SemilatticeInf

variable [SemilatticeInf L] [OrderTop L] {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ NDelta.{w} 1}
  {m : ℕ} {i₀ i₁ : Fin m}

/-- A tensor product of a pullback of the nerve of the finite families of elements of `L`,
along a map that cuts `[2]` into two points, preserves the colimits of a shape `K` exactly
when the meet carries a least upper bound of the vertices of a diagram of shape `K` in the
pairs of elements of `L` to a least upper bound of the meets. -/
theorem preservesColimitsOfShape_iff_of_isMonoidalProduct (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) (K : SSet.{w}) :
    PreservesColimitsOfShape K T ↔
      ∀ (q : K ⟶ nerve (OrderPair L)) (x : OrderPair L),
        IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (q.app _ k)) x →
          IsLUB (Set.range fun k : K _⦋0⦌ =>
            (nerveEquiv (q.app _ k)).fst ⊓ (nerveEquiv (q.app _ k)).snd) (x.fst ⊓ x.snd) := by
  let e := deltaIso sq hg.app_corolla
  let E : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ≅
      nerve (OrderPair L) := (e ⊗ᵢ e) ≪≫ nerveProdOrderIso L
  have h₁ : T = E.hom ≫ nerveMap (monotone_inf (L := L)).functor ≫ e.symm.hom := by
    rw [eq_of_isMonoidalProduct sq hg hT]
    simp only [E, e, infMap, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  have h₂ : nerveMap (monotone_inf (L := L)).functor = E.symm.hom ≫ T ≫ e.hom := by
    rw [h₁]
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  rw [← preservesColimitsOfShape_nerveMap_iff _ (monotone_inf (L := L)) K]
  constructor
  · intro h
    rw [h₂]
    exact h.iso_comp_iso E.symm e
  · intro h
    rw [h₁]
    exact h.iso_comp_iso E e.symm

/-- If the meet with `v` does not commute with the least upper bound of an increasing sequence
`s`, no tensor product of a pullback of the nerve of the finite families of elements of `L`,
along a map that cuts `[2]` into two points, preserves the colimits of the shape of the nerve
of the natural numbers: the pairs `(s n, v)` have least upper bound `(⨆ n, s n, v)`. -/
theorem not_preservesColimitsOfShape_nerve_nat (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) {v : L} {s : ℕ → L}
    (hs : Monotone s) {a b : L} (ha : IsLUB (Set.range s) a)
    (hb : IsLUB (Set.range fun n => s n ⊓ v) b) (h : a ⊓ v ≠ b) :
    ¬ PreservesColimitsOfShape (nerve (ULift.{w} ℕ)) T := by
  intro hp
  have hmono : Monotone fun n : ULift.{w} ℕ => (⟨s n.down, v⟩ : OrderPair L) :=
    fun _ _ hab => ⟨hs hab, le_rfl⟩
  have hlub : IsLUB (Set.range fun k : (nerve (ULift.{w} ℕ)) _⦋0⦌ =>
      nerveEquiv ((nerveMap hmono.functor).app _ k)) (⟨a, v⟩ : OrderPair L) := by
    constructor
    · rintro _ ⟨k, rfl⟩
      exact ⟨ha.1 ⟨(nerveEquiv k).down, rfl⟩, le_rfl⟩
    · intro y hy
      exact ⟨ha.2 (by rintro _ ⟨n, rfl⟩; exact (hy ⟨nerveEquiv.symm ⟨n⟩, rfl⟩).1),
        (hy ⟨nerveEquiv.symm ⟨0⟩, rfl⟩).2⟩
  have h₃ := (preservesColimitsOfShape_iff_of_isMonoidalProduct sq hg hT _).1 hp
    (nerveMap hmono.functor) _ hlub
  have hrange : Set.range (fun k : (nerve (ULift.{w} ℕ)) _⦋0⦌ =>
      (nerveEquiv ((nerveMap hmono.functor).app _ k)).fst ⊓
        (nerveEquiv ((nerveMap hmono.functor).app _ k)).snd) = Set.range fun n => s n ⊓ v := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(nerveEquiv k).down, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨nerveEquiv.symm ⟨n⟩, rfl⟩
  rw [hrange] at h₃
  exact h (h₃.unique hb)

/-- If the least element of `L` is not the greatest, no tensor product of a pullback of the
nerve of the finite families of elements of `L`, along a map that cuts `[2]` into two points,
preserves the colimits of the shape of the horn `Λ[2, 0]`, two edges out of one vertex: the
pairs `(⊥, ⊥)`, `(⊤, ⊥)` and `(⊥, ⊤)` have least upper bound `(⊤, ⊤)`, and their meets are
`⊥`. -/
theorem not_preservesColimitsOfShape_horn [OrderBot L] (hL : (⊥ : L) ≠ ⊤)
    (sq : IsPullback t p (proj L) g) (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) :
    ¬ PreservesColimitsOfShape (Λ[2, 0] : SSet.{w}) T := by
  intro hp
  let c : Fin 3 → OrderPair L := ![⟨⊥, ⊥⟩, ⟨⊤, ⊥⟩, ⟨⊥, ⊤⟩]
  obtain ⟨q, hq⟩ := exists_horn_two_zero_nerve (c 0) (c 1) (c 2)
    (⟨bot_le, le_rfl⟩ : c 0 ≤ c 1) (⟨le_rfl, bot_le⟩ : c 0 ≤ c 2)
  have hq' : ∀ j : Fin 3, nerveEquiv (q.app _ (hornVertex 0 0 j)) = c j := fun j => by
    rw [hq, Equiv.apply_symm_apply]
    fin_cases j <;> rfl
  have hlub : IsLUB (Set.range fun k : (Λ[2, 0] : SSet.{w}) _⦋0⦌ => nerveEquiv (q.app _ k))
      (⟨⊤, ⊤⟩ : OrderPair L) := by
    constructor
    · rintro _ ⟨k, rfl⟩
      exact ⟨le_top, le_top⟩
    · intro y hy
      have h₁ : c 1 ≤ y := hy ⟨hornVertex 0 0 1, hq' 1⟩
      have h₂ : c 2 ≤ y := hy ⟨hornVertex 0 0 2, hq' 2⟩
      exact ⟨h₁.1, h₂.2⟩
  have h₃ := (preservesColimitsOfShape_iff_of_isMonoidalProduct sq hg hT _).1 hp q _ hlub
  have hbot : (⊥ : L) ∈ upperBounds (Set.range fun k : (Λ[2, 0] : SSet.{w}) _⦋0⦌ =>
      (nerveEquiv (q.app _ k)).fst ⊓ (nerveEquiv (q.app _ k)).snd) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = hornVertex 0 0 j := ⟨_, eq_hornVertex 0 0 k⟩
    change (nerveEquiv (q.app _ (hornVertex 0 0 j))).fst ⊓
      (nerveEquiv (q.app _ (hornVertex 0 0 j))).snd ≤ ⊥
    rw [hq']
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right
    · exact inf_le_left
  exact hL (le_antisymm bot_le ((le_of_eq (inf_idem (⊤ : L)).symm).trans (h₃.2 hbot)))

end SemilatticeInf

/-- For a frame `L`, every tensor product of a pullback of the nerve of the finite families
of elements of `L`, along a map that cuts `[2]` into two points, preserves the colimits of
every sifted shape. -/
theorem preservesColimitsOfShape_of_isSifted [Order.Frame L] {t : V ⟶ nerve (MeetFam L)}
    {p : V ⟶ NDelta.{w} 1} {m : ℕ} {i₀ i₁ : Fin m} (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) {K : SSet.{w}}
    (hK : IsSifted K) : PreservesColimitsOfShape K T :=
  (preservesColimitsOfShape_iff_of_isMonoidalProduct sq hg hT K).2 fun q _ hx =>
    OrderPair.isLUB_inf_of_directed (fun k : K _⦋0⦌ => nerveEquiv (q.app _ k))
      (hK.exists_le_le _ fun e => nerve_le_of_edge q e) hx

end MeetFam

end InfinityCat
