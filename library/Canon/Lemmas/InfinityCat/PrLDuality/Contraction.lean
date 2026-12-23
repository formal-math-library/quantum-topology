import Canon.Lemmas.InfinityCat.PrLDuality.CylinderMaps
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension

/-!
# Families of arrows along a fibrewise contraction

Let `π : W ⟶ T` have a section `z` and a contraction of `W` onto the image of `z` over `T`.  A
family of arrows of a quasicategory over `W` whose targets come from `T` is determined by its
restriction along `z`, relative to any simplicial subset of `T`: this is the Yoneda lemma for
transformations between comma categories.  Dually for sources that come from `T` and a
contraction in the other direction.

## Main results

* `InfinityCat.exists_cylinder_of_contraction`: extension when the contraction ends in `z`.
* `InfinityCat.exists_cylinder_of_expansion`: extension when the contraction starts in `z`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X W T : SSet.{u}}

/-- The values of a map on the end `i` of a cylinder. -/
theorem endMap_comp_app {Y : SSet.{u}} (i : Fin 2) (h : Δ[1] ⊗ Y ⟶ X) {d : SimplexCategoryᵒᵖ}
    (y : Y.obj d) : (HomInitial.endMap i Y ≫ h).app d y = h.app d (endSimplex d i, y) := rfl

/-- Equal maps on a cylinder have equal values. -/
theorem congr_cylinder {Y : SSet.{u}} {f g : Δ[1] ⊗ Y ⟶ X} (h : f = g) (d : SimplexCategoryᵒᵖ)
    (s : (Δ[1] : SSet.{u}).obj d) (y : Y.obj d) : f.app d (s, y) = g.app d (s, y) :=
  h ▸ rfl

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_map_const (v : X _⦋0⦌) :
    X.IsInvertibleEdge (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :=
  ⟨(Edge.InvStruct.invStructId v).ofEq (congrArg (fun φ => X.map (Quiver.Hom.op φ) v)
    (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))⟩

variable [Quasicategory X] {π : W ⟶ T} {z : T ⟶ W} (hz : z ≫ π = 𝟙 T) (H : Δ[1] ⊗ W ⟶ W)
  (hπ : H ≫ π = snd _ _ ≫ π) (hHz : Δ[1] ◁ z ≫ H = snd _ _ ≫ z)

include hz hπ hHz in
/-- A family of arrows over `π⁻¹A` and one over `T`, agreeing on `A`, whose targets are the values
of `e₁ : T ⟶ X`, extend to `W` when `H` contracts `W` to the image of `z` at the time `1`. -/
theorem exists_cylinder_of_contraction (hH₀ : HomInitial.endMap 0 W ≫ H = 𝟙 W)
    (hH₁ : HomInitial.endMap 1 W ≫ H = π ≫ z) (e₀ : W ⟶ X) (e₁ : T ⟶ X) (A : T.Subcomplex)
    (Ψ₀ : Δ[1] ⊗ (A.preimage π : SSet.{u}) ⟶ X)
    (hΨ₀ : HomInitial.endMap 0 _ ≫ Ψ₀ = (A.preimage π).ι ≫ e₀)
    (hΨ₁ : HomInitial.endMap 1 _ ≫ Ψ₀ = (A.preimage π).ι ≫ π ≫ e₁)
    (ε : Δ[1] ⊗ T ⟶ X) (hε₀ : HomInitial.endMap 0 T ≫ ε = z ≫ e₀)
    (hε₁ : HomInitial.endMap 1 T ≫ ε = e₁)
    (hcompat : ∀ d (t : (Δ[1] : SSet.{u}).obj d) (w : W.obj d) (hw : w ∈ (A.preimage π).obj d),
      w = z.app d (π.app d w) → Ψ₀.app d (t, ⟨w, hw⟩) = ε.app d (t, π.app d w)) :
    ∃ Ψ : Δ[1] ⊗ W ⟶ X, Δ[1] ◁ (A.preimage π).ι ≫ Ψ = Ψ₀ ∧ Δ[1] ◁ z ≫ Ψ = ε ∧
      HomInitial.endMap 0 W ≫ Ψ = e₀ ∧ HomInitial.endMap 1 W ≫ Ψ = π ≫ e₁ := by
  have hzπ : ∀ d (t : T.obj d), π.app d (z.app d t) = t := fun d t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hz d) t
  have hHπ : ∀ d s (w : W.obj d), π.app d (H.app d (s, w)) = π.app d w := fun d s w =>
    congr_cylinder hπ d s w
  have hHfix : ∀ d s (w : W.obj d), w = z.app d (π.app d w) → H.app d (s, w) = w := by
    intro d s w hw
    conv_lhs => rw [hw]
    exact (congr_cylinder hHz d s (π.app d w)).trans hw.symm
  -- the part of the cylinder over `A` and over the section
  let P : (Δ[1] ⊗ W : SSet.{u}).Subcomplex := (A.preimage π).preimage (snd _ _)
  let Z : (Δ[1] ⊗ W : SSet.{u}).Subcomplex := (Subcomplex.range z).preimage (snd _ _)
  have hZ : ∀ d (w : W.obj d), w ∈ (Subcomplex.range z).obj d → w = z.app d (π.app d w) := by
    rintro d _ ⟨t, rfl⟩
    rw [hzπ]
  let gP : Δ[1] ⊗ (P : SSet.{u}) ⟶ X :=
    lift (snd _ _ ≫ P.ι ≫ fst _ _) (Subcomplex.lift (Δ[1] ◁ (P.ι ≫ snd _ _) ≫ H) (by
      rintro d _ ⟨⟨s, ⟨⟨t, w⟩, hw⟩⟩, rfl⟩
      change π.app d (H.app d (s, w)) ∈ A.obj d
      rw [hHπ]
      exact hw)) ≫ Ψ₀
  let gZ : Δ[1] ⊗ (Z : SSet.{u}) ⟶ X :=
    snd _ _ ≫ lift (Z.ι ≫ fst _ _) (Z.ι ≫ snd _ _ ≫ π) ≫ ε
  obtain ⟨gPZ, hgP, hgZ⟩ := exists_cylinder_sup gP gZ (fun d s x ha hb => by
    have hx := hZ d x.2 hb
    have h1 : H.app d (s, x.2) = x.2 := hHfix d s x.2 hx
    change Ψ₀.app d (x.1, ⟨H.app d (s, x.2), _⟩) = ε.app d (x.1, π.app d x.2)
    refine (hcompat d x.1 _ _ ?_).trans (congrArg (fun p => ε.app d (x.1, p)) (hHπ d s x.2))
    rw [hHπ, h1]
    exact hx)
  obtain ⟨gE, hgE₀, hgE₁⟩ := exists_cylinder_ends (H ≫ e₀) (snd _ _ ≫ π ≫ e₁)
  obtain ⟨g, hg, hgPZ⟩ := exists_cylinder_sup (A := endsSub W) (B := P ⊔ Z) gE gPZ
    (fun d s x ha hb => by
      obtain ⟨t, w⟩ := x
      obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub ha
      rcases hb with hb | hb
      · obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d s w ha).trans (Eq.trans ?_ (hgP d s _ hb).symm)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₀ d)
            ⟨H.app d (s, w), _⟩).symm
        · refine (hgE₁ d s w ha).trans (Eq.trans ?_ (hgP d s _ hb).symm)
          refine Eq.trans (congrArg (e₁.app d) (hHπ d s w).symm)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ d) ⟨H.app d (s, w), ?_⟩).symm
          change π.app d (H.app d (s, w)) ∈ A.obj d
          rw [hHπ]
          exact hb
      · have hx := hZ d w hb
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d s w ha).trans (Eq.trans ?_ (hgZ d s _ hb).symm)
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hε₀ d) _).symm
          exact congrArg (e₀.app d) ((hHfix d s w hx).trans hx)
        · refine (hgE₁ d s w ha).trans (Eq.trans ?_ (hgZ d s _ hb).symm)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ d) _).symm)
  let w₁ : Δ[1] ⊗ W ⟶ X := lift (fst _ _) (snd _ _ ≫ π) ≫ ε
  obtain ⟨L, hL, -⟩ := exists_extension_one_of_invertible (endsSub W ⊔ (P ⊔ Z))
    (fun b => Or.inl (vertex_mem_endsSub b)) g w₁ (by
      ext d ⟨⟨t, w⟩, h | h | h⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub h
        refine (hg d (endSimplex d 1) _ h).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d _ w h).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hε₀ d) _).symm
          exact congrArg (e₀.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w)
        · refine (hgE₁ d _ w h).trans ?_
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ d) _).symm
      · refine ((hgPZ d (endSimplex d 1) _ (Or.inl h)).trans (hgP d _ _ h)).trans ?_
        have h₁ : H.app d (endSimplex d 1, w) = z.app d (π.app d w) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w
        change Ψ₀.app d (t, ⟨H.app d (endSimplex d 1, w), _⟩) = ε.app d (t, π.app d w)
        refine (hcompat d t _ _ ?_).trans
          (congrArg (fun p => ε.app d (t, p)) (hHπ d _ w))
        rw [hHπ]
        exact h₁
      · exact (hgPZ d (endSimplex d 1) _ (Or.inr h)).trans (hgZ d _ _ h))
    (fun n b hb hbA => by
      have hends := ends_of_notMem_endsSub fun h => hbA (Or.inl h)
      let bl := (Δ[1] ⊗ W : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b
      have hbl : bl = (endSimplex (op ⦋0⦌) 1, bl.2) :=
        Prod.ext (stdSimplex.ext _ _ fun _ => hends.2) rfl
      have e : ∀ (p : ((endsSub W ⊔ (P ⊔ Z) : (Δ[1] ⊗ W : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌),
          p.1 = bl → SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const p) ≫ g) =
            X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (e₁.app _ (π.app _ bl.2)) := by
        intro p hp
        obtain ⟨p, hpm⟩ := p
        obtain rfl : p = bl := hp
        have hmem : ((endSimplex (op ⦋1⦌) 1, W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op bl.2) :
            (Δ[1] ⊗ W : SSet.{u}).obj _) ∈ (endsSub W).obj _ := endSimplex_mem_endsSub _ _
        refine Eq.trans ?_ ((hg _ (SSet.yonedaEquiv (𝟙 Δ[1])) _ hmem).trans ((hgE₁ _ _ _ hmem).trans
          ?_))
        · refine congrArg (g.app _) (Prod.ext rfl (Subtype.ext ?_))
          change (Δ[1] ⊗ W : SSet.{u}).map _ bl = _
          conv_lhs => rw [hbl]
          exact Prod.ext (map_endSimplex _ _) rfl
        · change e₁.app _ (π.app _ (W.map _ bl.2)) = _
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact cast (congrArg X.IsInvertibleEdge (e _ rfl).symm) (isInvertibleEdge_map_const _))
  refine ⟨HomInitial.endMap 0 _ ≫ L, ?_, ?_, ?_, ?_⟩
  · ext d ⟨t, w, hw⟩
    have hm : ((t, w) : (Δ[1] ⊗ W : SSet.{u}).obj d) ∈ P.obj d := hw
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(t, w), Or.inr (Or.inl hm)⟩).trans ?_
    refine ((hgPZ d _ _ (Or.inl hm)).trans (hgP d _ _ hm)).trans ?_
    have h₀ : H.app d (endSimplex d 0, w) = w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w
    exact congrArg (fun p => Ψ₀.app d (t, p)) (Subtype.ext h₀)
  · ext d ⟨t, x⟩
    have hm : ((t, z.app d x) : (Δ[1] ⊗ W : SSet.{u}).obj d) ∈ Z.obj d := ⟨x, rfl⟩
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(t, z.app d x), Or.inr (Or.inr hm)⟩).trans ?_
    refine ((hgPZ d _ _ (Or.inr hm)).trans (hgZ d _ _ hm)).trans ?_
    exact congrArg (fun p => ε.app d (t, p)) (hzπ d x)
  · ext d w
    have hm := endSimplex_mem_endsSub (T := W) (d := d) 0 w
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(endSimplex d 0, w), Or.inl hm⟩).trans ?_
    refine ((hg d _ _ hm).trans (hgE₀ d _ _ hm)).trans ?_
    exact congrArg (e₀.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w)
  · ext d w
    have hm := endSimplex_mem_endsSub (T := W) (d := d) 1 w
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(endSimplex d 1, w), Or.inl hm⟩).trans ?_
    exact (hg d _ _ hm).trans (hgE₁ d _ _ hm)

include hz hπ hHz in
/-- A family of arrows over `π⁻¹A` and one over `T`, agreeing on `A`, whose sources are the values
of `e₀ : T ⟶ X`, extend to `W` when `H` expands the image of `z` to `W` from the time `0`. -/
theorem exists_cylinder_of_expansion (hH₀ : HomInitial.endMap 0 W ≫ H = π ≫ z)
    (hH₁ : HomInitial.endMap 1 W ≫ H = 𝟙 W) (e₀ : T ⟶ X) (e₁ : W ⟶ X) (A : T.Subcomplex)
    (Ψ₀ : Δ[1] ⊗ (A.preimage π : SSet.{u}) ⟶ X)
    (hΨ₀ : HomInitial.endMap 0 _ ≫ Ψ₀ = (A.preimage π).ι ≫ π ≫ e₀)
    (hΨ₁ : HomInitial.endMap 1 _ ≫ Ψ₀ = (A.preimage π).ι ≫ e₁)
    (ε : Δ[1] ⊗ T ⟶ X) (hε₀ : HomInitial.endMap 0 T ≫ ε = e₀)
    (hε₁ : HomInitial.endMap 1 T ≫ ε = z ≫ e₁)
    (hcompat : ∀ d (t : (Δ[1] : SSet.{u}).obj d) (w : W.obj d) (hw : w ∈ (A.preimage π).obj d),
      w = z.app d (π.app d w) → Ψ₀.app d (t, ⟨w, hw⟩) = ε.app d (t, π.app d w)) :
    ∃ Ψ : Δ[1] ⊗ W ⟶ X, Δ[1] ◁ (A.preimage π).ι ≫ Ψ = Ψ₀ ∧ Δ[1] ◁ z ≫ Ψ = ε ∧
      HomInitial.endMap 0 W ≫ Ψ = π ≫ e₀ ∧ HomInitial.endMap 1 W ≫ Ψ = e₁ := by
  have hzπ : ∀ d (t : T.obj d), π.app d (z.app d t) = t := fun d t =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hz d) t
  have hHπ : ∀ d s (w : W.obj d), π.app d (H.app d (s, w)) = π.app d w := fun d s w =>
    congr_cylinder hπ d s w
  have hHfix : ∀ d s (w : W.obj d), w = z.app d (π.app d w) → H.app d (s, w) = w := by
    intro d s w hw
    conv_lhs => rw [hw]
    exact (congr_cylinder hHz d s (π.app d w)).trans hw.symm
  -- the part of the cylinder over `A` and over the section
  let P : (Δ[1] ⊗ W : SSet.{u}).Subcomplex := (A.preimage π).preimage (snd _ _)
  let Z : (Δ[1] ⊗ W : SSet.{u}).Subcomplex := (Subcomplex.range z).preimage (snd _ _)
  have hZ : ∀ d (w : W.obj d), w ∈ (Subcomplex.range z).obj d → w = z.app d (π.app d w) := by
    rintro d _ ⟨t, rfl⟩
    rw [hzπ]
  let gP : Δ[1] ⊗ (P : SSet.{u}) ⟶ X :=
    lift (snd _ _ ≫ P.ι ≫ fst _ _) (Subcomplex.lift (Δ[1] ◁ (P.ι ≫ snd _ _) ≫ H) (by
      rintro d _ ⟨⟨s, ⟨⟨t, w⟩, hw⟩⟩, rfl⟩
      change π.app d (H.app d (s, w)) ∈ A.obj d
      rw [hHπ]
      exact hw)) ≫ Ψ₀
  let gZ : Δ[1] ⊗ (Z : SSet.{u}) ⟶ X :=
    snd _ _ ≫ lift (Z.ι ≫ fst _ _) (Z.ι ≫ snd _ _ ≫ π) ≫ ε
  obtain ⟨gPZ, hgP, hgZ⟩ := exists_cylinder_sup gP gZ (fun d s x ha hb => by
    have hx := hZ d x.2 hb
    have h1 : H.app d (s, x.2) = x.2 := hHfix d s x.2 hx
    change Ψ₀.app d (x.1, ⟨H.app d (s, x.2), _⟩) = ε.app d (x.1, π.app d x.2)
    refine (hcompat d x.1 _ _ ?_).trans (congrArg (fun p => ε.app d (x.1, p)) (hHπ d s x.2))
    rw [hHπ, h1]
    exact hx)
  obtain ⟨gE, hgE₀, hgE₁⟩ := exists_cylinder_ends (snd _ _ ≫ π ≫ e₀) (H ≫ e₁)
  obtain ⟨g, hg, hgPZ⟩ := exists_cylinder_sup (A := endsSub W) (B := P ⊔ Z) gE gPZ
    (fun d s x ha hb => by
      obtain ⟨t, w⟩ := x
      obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub ha
      rcases hb with hb | hb
      · obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d s w ha).trans (Eq.trans ?_ (hgP d s _ hb).symm)
          refine Eq.trans (congrArg (e₀.app d) (hHπ d s w).symm)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₀ d) ⟨H.app d (s, w), ?_⟩).symm
          change π.app d (H.app d (s, w)) ∈ A.obj d
          rw [hHπ]
          exact hb
        · refine (hgE₁ d s w ha).trans (Eq.trans ?_ (hgP d s _ hb).symm)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΨ₁ d)
            ⟨H.app d (s, w), _⟩).symm
      · have hx := hZ d w hb
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d s w ha).trans (Eq.trans ?_ (hgZ d s _ hb).symm)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hε₀ d) _).symm
        · refine (hgE₁ d s w ha).trans (Eq.trans ?_ (hgZ d s _ hb).symm)
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ d) _).symm
          exact congrArg (e₁.app d) ((hHfix d s w hx).trans hx))
  let w₁ : Δ[1] ⊗ W ⟶ X := lift (fst _ _) (snd _ _ ≫ π) ≫ ε
  obtain ⟨L, hL, -⟩ := exists_extension_zero_of_invertible (endsSub W ⊔ (P ⊔ Z))
    (fun b => Or.inl (vertex_mem_endsSub b)) g w₁ (by
      ext d ⟨⟨t, w⟩, h | h | h⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub h
        refine (hg d (endSimplex d 0) _ h).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d _ w h).trans ?_
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hε₀ d) _).symm
        · refine (hgE₁ d _ w h).trans ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ d) _).symm
          exact congrArg (e₁.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w)
      · refine ((hgPZ d (endSimplex d 0) _ (Or.inl h)).trans (hgP d _ _ h)).trans ?_
        have h₁ : H.app d (endSimplex d 0, w) = z.app d (π.app d w) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w
        change Ψ₀.app d (t, ⟨H.app d (endSimplex d 0, w), _⟩) = ε.app d (t, π.app d w)
        refine (hcompat d t _ _ ?_).trans
          (congrArg (fun p => ε.app d (t, p)) (hHπ d _ w))
        rw [hHπ]
        exact h₁
      · exact (hgPZ d (endSimplex d 0) _ (Or.inr h)).trans (hgZ d _ _ h))
    (fun n b hb hbA => by
      have hends := ends_of_notMem_endsSub fun h => hbA (Or.inl h)
      let bl := (Δ[1] ⊗ W : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b
      have hbl : bl = (endSimplex (op ⦋0⦌) 0, bl.2) :=
        Prod.ext (stdSimplex.ext _ _ fun _ => hends.1) rfl
      have e : ∀ (p : ((endsSub W ⊔ (P ⊔ Z) : (Δ[1] ⊗ W : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌),
          p.1 = bl → SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const p) ≫ g) =
            X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (e₀.app _ (π.app _ bl.2)) := by
        intro p hp
        obtain ⟨p, hpm⟩ := p
        obtain rfl : p = bl := hp
        have hmem : ((endSimplex (op ⦋1⦌) 0, W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op bl.2) :
            (Δ[1] ⊗ W : SSet.{u}).obj _) ∈ (endsSub W).obj _ := endSimplex_mem_endsSub _ _
        refine Eq.trans ?_ ((hg _ (SSet.yonedaEquiv (𝟙 Δ[1])) _ hmem).trans ((hgE₀ _ _ _ hmem).trans
          ?_))
        · refine congrArg (g.app _) (Prod.ext rfl (Subtype.ext ?_))
          change (Δ[1] ⊗ W : SSet.{u}).map _ bl = _
          conv_lhs => rw [hbl]
          exact Prod.ext (map_endSimplex _ _) rfl
        · change e₀.app _ (π.app _ (W.map _ bl.2)) = _
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact cast (congrArg X.IsInvertibleEdge (e _ rfl).symm) (isInvertibleEdge_map_const _))
  refine ⟨HomInitial.endMap 1 _ ≫ L, ?_, ?_, ?_, ?_⟩
  · ext d ⟨t, w, hw⟩
    have hm : ((t, w) : (Δ[1] ⊗ W : SSet.{u}).obj d) ∈ P.obj d := hw
    refine (congr_cylinder hL d (endSimplex d 1) ⟨(t, w), Or.inr (Or.inl hm)⟩).trans ?_
    refine ((hgPZ d _ _ (Or.inl hm)).trans (hgP d _ _ hm)).trans ?_
    have h₀ : H.app d (endSimplex d 1, w) = w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w
    exact congrArg (fun p => Ψ₀.app d (t, p)) (Subtype.ext h₀)
  · ext d ⟨t, x⟩
    have hm : ((t, z.app d x) : (Δ[1] ⊗ W : SSet.{u}).obj d) ∈ Z.obj d := ⟨x, rfl⟩
    refine (congr_cylinder hL d (endSimplex d 1) ⟨(t, z.app d x), Or.inr (Or.inr hm)⟩).trans ?_
    refine ((hgPZ d _ _ (Or.inr hm)).trans (hgZ d _ _ hm)).trans ?_
    exact congrArg (fun p => ε.app d (t, p)) (hzπ d x)
  · ext d w
    have hm := endSimplex_mem_endsSub (T := W) (d := d) 0 w
    refine (congr_cylinder hL d (endSimplex d 1) ⟨(endSimplex d 0, w), Or.inl hm⟩).trans ?_
    exact (hg d _ _ hm).trans (hgE₀ d _ _ hm)
  · ext d w
    have hm := endSimplex_mem_endsSub (T := W) (d := d) 1 w
    refine (congr_cylinder hL d (endSimplex d 1) ⟨(endSimplex d 1, w), Or.inl hm⟩).trans ?_
    refine ((hg d _ _ hm).trans (hgE₁ d _ _ hm)).trans ?_
    exact congrArg (e₁.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w)

end InfinityCat
