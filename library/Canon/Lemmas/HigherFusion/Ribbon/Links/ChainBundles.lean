import Canon.Lemmas.HigherFusion.Ribbon.Links.Cells
import Canon.Lemmas.HigherFusion.Ribbon.Links.Families
import Canon.Lemmas.HigherFusion.Ribbon.Strata.FromChains

/-!
# Bundles of chains of framed maps that are fibre bundles over the walls

The bundle over the simplex of a chain of framed maps satisfies the condition on the link maps if
and only if the framed maps are fibre bundles over the walls.  Slides after the framed maps deform
every chain into such a chain, and keep such chains.

## Main results

* `HigherFusion.isConstructible_chainBundle_iff`: the condition for bundles of chains.
* `HigherFusion.isConstructible_chainBundle_slides`,
  `HigherFusion.isConstructible_chainBundle_slides_one`: the slides keep it, and lead to it.
-/

open CategoryTheory HigherBord HigherCat Opposite Simplicial Set

noncomputable section

namespace HigherFusion

open Region

variable {q n : ℕ}

/-- The bundle of a chain of framed maps satisfies the condition on the link maps if and only if the
framed maps are fibre bundles over the walls. -/
theorem Region.SimplexBundle.isConstructible_ofMaps_iff {P : ParameterSpace}
    {D : Fin (n + 1) → Region P} {f : ∀ i j : Fin (n + 1), i ≤ j → Map (D j) (D i)}
    {hid : ∀ i, f i i le_rfl = Map.id (D i)}
    {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')} :
    (SimplexBundle.ofMaps D f hid hcomp).IsConstructible ↔
      ∀ i j (h : i ≤ j), (f i j h).IsClean := by
  have hl {i j} (h : i ≤ j) {z} (hz : z ∈ (SimplexBundle.ofMaps D f hid hcomp).U j)
      (hi : z.2.2 ∈ face i j) := SimplexBundle.ofMaps_of_mem (hid := hid) (hcomp := hcomp) h hz hi
  constructor
  · intro H i j h
    let u : Fin j → ℝ := fun k => if (k : ℕ) = i then 0 else 1
    have hu : u ∈ face i j := ⟨fun k => by
      simp only [u]
      split_ifs <;> simp, fun _ => if_pos rfl⟩
    have hU : ∀ z ∈ (f i j h).U, (z.1, z.2, u) ∈ (SimplexBundle.ofMaps D f hid hcomp).U j :=
      fun z hz => ⟨(f i j h).subset hz, hu.1, fun k hk => by
        have hk' : (k : ℕ) = i := by_contra fun h => one_ne_zero ((if_neg h).symm.trans hk)
        obtain rfl : (⟨k, k.2.trans j.2⟩ : Fin (n + 1)) = i := Fin.ext hk'
        exact hz⟩
    exact (H i j h).pull (θ := fun s => (s, u))
      (P.contDiff_vec_retract.prodMk contDiff_const) (fun z hz => ⟨hU z hz, hu⟩)
      (fun _ _ _ _ h => ⟨h, fun _ => Iff.rfl⟩) (fun _ _ => Iff.rfl)
        (fun z hz => (hl h (hU z hz) hu).1.symm)
          (fun z hz => congrFun (hl h (hU z hz) hu).2.symm 0) fun _ => rfl
  · intro H i j h
    exact IsCleanOver.pull (r := Eq) (H i j h) (θ := Prod.fst) ParameterSpace.isSmooth_fst
      (fun z hz => mem_of_mem_mapsSet hid h hz.1 hz.2) (fun _ _ _ _ h => h.1) (fun _ _ => Iff.rfl)
        (fun z hz => (hl h hz.1 hz.2).1) (fun z hz => congrFun (hl h hz.1 hz.2).2 0)
          fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- A class of maps with identities and composites contains all maps of a chain if it contains the
single arrows. -/
theorem mem_map_of_succ {C : Type*} [Category C] (W : MorphismProperty C) [W.IsMultiplicative]
    (x : ComposableArrows C n) (h : ∀ i (hi : i < n), W (x.map' i (i + 1))) {i j : Fin (n + 1)}
    (f : i ⟶ j) : W (x.map f) := by
  have H : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n), W (x.map' i j) := fun i j hij => by
    induction hij with
    | refl => exact fun hj => x.map'_self i ▸ W.id_mem _
    | step hk ih =>
      intro hj
      rw [x.map'_comp i _ _ hk (Nat.le_succ _)]
      exact W.comp_mem _ _ (ih _) (h _ _)
  exact H i j (leOfHom f) (Nat.lt_succ_iff.1 j.2)

/-- The bundle of a chain of framed maps of cells satisfies the condition on the link maps if and
only if the framed maps are fibre bundles over the walls. -/
theorem isConstructible_chainBundle_iff (x : ComposableArrows (RegionCell Cell.region q) n) :
    (chainBundle x).IsConstructible ↔ ∀ i (hi : i < n), cleanMaps q (x.map' i (i + 1)) :=
  SimplexBundle.isConstructible_ofMaps_iff.trans
    ⟨fun H i _ => H ⟨i, _⟩ ⟨i + 1, _⟩ _, fun H _ _ h => mem_map_of_succ _ x H (homOfLE h)⟩

variable (x : ComposableArrows (RegionCell Cell.region q) n)

/-- Slides after the framed maps keep the condition on the link maps. -/
theorem isConstructible_chainBundle_slides (hx : (chainBundle x).IsConstructible)
    (β : (Δ[1] : SSet.{0}) _⦋q⦌) : (chainBundle (chainMap (slidesAfter β) x)).IsConstructible :=
  (isConstructible_chainBundle_iff _).2 fun i hi =>
    chainMap_map' (slidesAfter β) x i hi ▸
      (Map.IsClean.comp_thinSlide (J := (x.obj' i).cell)
        ((isConstructible_chainBundle_iff x).1 hx i hi) β)

/-- The slides lead to chains with the condition on the link maps. -/
theorem isConstructible_chainBundle_slides_one :
    (chainBundle (chainMap (slidesAfter (SSet.stdSimplex.const 1 1 (op ⦋q⦌))) x)).IsConstructible :=
  (isConstructible_chainBundle_iff _).2 fun i hi =>
    chainMap_map' (slidesAfter _) x i hi ▸
      (Map.isClean_comp_thinSlide_one (J := (x.obj' i).cell) (x.map' i (i + 1)))

end HigherFusion

end
