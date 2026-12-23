import Canon.Lemmas.InfinityCat.Descent.CompositeSquare
import Canon.Lemmas.InfinityCat.Limits.FibreLimits
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Objects over a family, from a limit of final vertices

Let `q : Y ⟶ S` be an inner fibration, `ev : A ⊗ I ⟶ Y` a family of maps into its fibres over a
simplicial subset `ι : I ⟶ S` and `d` a section of it there.  An arrow from `ev(a, -)` to `d` is
an object of the comma simplicial set of `d` under `A ⟶ Γ(q)`.  If the arrows `ev(a, i) ⟶ d i`
have vertices final over `I`, collected by a
section `v`, and the diagram `V : I ⟶ A` of their objects has a limit `e`, then the composites
`e ⟶ V i ⟶ d i` form a terminal object of the comma: a boundary of objects over `d` is moved by
finality to a boundary of cones over `V`, filled, and moved back (compare the proof of
Lurie, *Higher algebra*, Corollary 4.7.5.3, and Lemma 4.7.4.19 of the same book).

## Main definitions and results

* `InfinityCat.IsTerminalPairing`: the terminal objects of the comma, as pairings.
* `InfinityCat.isTerminalPairing_of_final`, `InfinityCat.exists_isTerminalPairing`: the limit of
  the final vertices gives one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {A I S Y : SSet.{u}}

/-- The pair of a vertex `e` of `A` and a transformation `F` from `ev(e, -)` to the section `d`
is a *terminal pairing*: every boundary of such pairs that ends in it has a filler. -/
def IsTerminalPairing (q : Y ⟶ S) (ι : I ⟶ S) (ev : A ⊗ I ⟶ Y) (d : I ⟶ Y) (e : A _⦋0⦌)
    (F : Δ[1] ⊗ I ⟶ Y) : Prop :=
  (endIncl 0 I ≫ F = lift (SSet.const e) (𝟙 I) ≫ ev ∧ endIncl 1 I ≫ F = d ∧
    F ≫ q = snd _ _ ≫ ι) ∧
    ∀ (n : ℕ) (a : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (W : Δ[1] ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ Y),
      endIncl 0 _ ≫ W = lift (snd _ _ ≫ a) (fst _ _) ≫ ev →
      endIncl 1 _ ≫ W = fst _ _ ≫ d →
      W ≫ q = snd _ _ ≫ fst _ _ ≫ ι →
      a.app _ (boundaryVertex n (Fin.last (n + 1))) = e →
      (Δ[1] : SSet.{u}) ◁ lift (𝟙 I) (SSet.const (boundaryVertex n (Fin.last (n + 1)))) ≫ W = F →
        ∃ (b : Δ[n + 1] ⟶ A) (W' : Δ[1] ⊗ (I ⊗ Δ[n + 1]) ⟶ Y),
          ∂Δ[n + 1].ι ≫ b = a ∧ (Δ[1] : SSet.{u}) ◁ (I ◁ ∂Δ[n + 1].ι) ≫ W' = W ∧
            endIncl 0 _ ≫ W' = lift (snd _ _ ≫ b) (fst _ _) ≫ ev ∧
              endIncl 1 _ ≫ W' = fst _ _ ≫ d ∧ W' ≫ q = snd _ _ ≫ fst _ _ ≫ ι

variable {q : Y ⟶ S} {ι : I ⟶ S} {ev : A ⊗ I ⟶ Y} {d : I ⟶ Y}

/-- The parameter of a family of arrows into a section is that of its source. -/
theorem vertArrows.π₀_comp_snd [Mono ι] (hev : ev ≫ q = snd A I ≫ ι) (hd : d ≫ q = ι)
    {T : SSet.{u}}
    (m : T ⟶ vertArrows q ev d) :
    m ≫ vertArrows.π₀ q ev d ≫ snd A I = m ≫ vertArrows.π₁ q ev d := by
  have h := vertArrows.π₁_comp_proj m
  rw [hd, hev] at h
  refine (cancel_mono ι).1 ?_
  simp only [Category.assoc]
  exact h.symm

/-- A family of arrows into a section lies over its parameters. -/
theorem vertArrows.arrow_comp_q (hd : d ≫ q = ι) {T : SSet.{u}}
    (m : T ⟶ vertArrows q ev d) :
    vertArrows.arrow m ≫ q = snd _ _ ≫ m ≫ vertArrows.π₁ q ev d ≫ ι := by
  rw [vertArrows.arrow_comp_proj, ← vertArrows.π₁_comp_proj, hd]

/-- The last vertex of a simplex of a cylinder outside its end `0` lies on the end `1`. -/
theorem last_vertex_fst_eq_one {T : SSet.{u}} {n : ℕ} (b : (Δ[1] ⊗ T : SSet.{u}) _⦋n⦌)
    (hb : b ∉ (Subcomplex.range (endIncl 0 T)).obj (op ⦋n⦌)) :
    stdSimplex.asOrderHom b.1 (Fin.last n) = 1 := by
  by_contra h
  refine hb ⟨b.2, Prod.ext (asOrderHom_injective fun l => ?_) rfl⟩
  have hle := (stdSimplex.asOrderHom b.1).monotone (Fin.le_last l)
  have key : ∀ i j : Fin 2, i ≤ j → j ≠ 1 → (0 : Fin 2) = i := by decide
  exact key _ _ hle h

/-- **Final arrows and a limit give a terminal pairing**: if the arrows of a cylinder of families
of arrows end at `v`, whose values are final, and the objects of the cylinder form a limit cone,
then its start is a terminal pairing. -/
theorem isTerminalPairing_of_final [InnerFibration q] [Quasicategory S] [Mono ι]
    (hev : ev ≫ q = snd A I ≫ ι) (hd : d ≫ q = ι)
    (v : I ⟶ vertArrows q ev d) (hv : v ≫ vertArrows.π₁ q ev d = 𝟙 I)
    (hfin : ∀ i : I _⦋0⦌, IsFinalOver (vertArrows.π₁ q ev d) (v.app _ i))
    (h : I ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌) (h₀ : ι₀ ≫ h = SSet.const e)
    (h₁ : ι₁ ≫ h = v ≫ vertArrows.π₀ q ev d ≫ fst A I) (hlim : IsFinalCone h e)
    (g₀ : Δ[1] ⊗ I ⟶ vertArrows q ev d) (hg₀₁ : g₀ ≫ vertArrows.π₁ q ev d = snd _ _)
    (hg₀A : g₀ ≫ vertArrows.π₀ q ev d ≫ fst A I = lift (snd _ _) (fst _ _) ≫ h)
    (hg₀v : endIncl 1 I ≫ g₀ = v) :
    IsTerminalPairing q ι ev d e (vertArrows.arrow (endIncl 0 I ≫ g₀)) := by
  let F : Δ[1] ⊗ I ⟶ Y := vertArrows.arrow (endIncl 0 I ≫ g₀)
  have hv₀ : v ≫ vertArrows.π₀ q ev d = lift (v ≫ vertArrows.π₀ q ev d ≫ fst A I) (𝟙 I) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, vertArrows.π₀_comp_snd hev hd, hv]
  have hg₀₀ : g₀ ≫ vertArrows.π₀ q ev d = lift (lift (snd _ _) (fst _ _) ≫ h) (snd _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, hg₀A]
    · rw [lift_snd, Category.assoc, vertArrows.π₀_comp_snd hev hd, hg₀₁]
  have hswap : ∀ ε, endIncl ε I ≫ lift (snd _ _) (fst _ _) =
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    simp
  have he₀ : endIncl 0 I ≫ lift (lift (snd _ _) (fst _ _) ≫ h) (snd _ _) =
      lift (SSet.const e) (𝟙 I) := by
    rw [comp_lift, lift_snd, ← Category.assoc (endIncl 0 I), hswap, ← h₀]
    rfl
  have hgF : vertArrows.arrow (endIncl 0 I ≫ g₀) = F := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [vertArrows.endIncl_zero_arrow, Category.assoc, ← Category.assoc g₀, hg₀₀,
      ← Category.assoc, he₀]
  · rw [vertArrows.endIncl_one_arrow, Category.assoc, ← Category.assoc g₀, hg₀₁,
      lift_snd_assoc, Category.id_comp]
  · rw [vertArrows.arrow_comp_q hd, Category.assoc, reassoc_of% hg₀₁, lift_snd_assoc,
      Category.id_comp]
  intro n a W hW₀ hW₁ hWq ha hWlast
  let L : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let il : I ⟶ I ⊗ (∂Δ[n + 1] : SSet.{u}) := lift (𝟙 I) (SSet.const L)
  have : Mono il := mono_of_mono_fac (lift_fst _ _ : il ≫ fst _ _ = 𝟙 I)
  -- the boundary of objects, moved to a boundary of families of final arrows
  obtain ⟨mW, hmW₀, hmW₁, hmWa⟩ := vertArrows.exists_lift (q := q) (f₀ := ev) (f₁ := d)
    (lift (snd I (∂Δ[n + 1] : SSet.{u}) ≫ a) (fst _ _)) (fst _ _) W hW₀ hW₁
    (by rw [hWq, hev, lift_snd_assoc])
  obtain ⟨w, hwe, hwc⟩ := endsUnion.exists_desc il ![mW, fst _ _ ≫ v] g₀ (fun ε => by
    match ε with
    | 0 =>
      change _ = il ≫ mW
      refine vertArrows.hom_ext ?_ ?_ ?_
      · rw [Category.assoc, hg₀₀, he₀, Category.assoc, hmW₀, comp_lift, lift_fst,
          ← Category.assoc il, lift_snd, const_comp, ha]
      · rw [Category.assoc, hg₀₁, lift_snd, Category.assoc, hmW₁, lift_fst]
      · rw [hgF, vertArrows.arrow_comp, hmWa, hWlast]
    | 1 =>
      change _ = il ≫ fst _ _ ≫ v
      rw [hg₀v, lift_fst_assoc, Category.id_comp])
  have hends : ∀ k : (Δ[1] ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u})) : SSet.{u}) _⦋0⦌,
      k ∈ (endsUnion il).obj (op ⦋0⦌) := fun k => by
    obtain ⟨ε, b, rfl⟩ := exists_endIncl_app_eq k
    exact ((endsUnion.ofEnd il ε).app _ b).2
  obtain ⟨g, hgw, hgπ⟩ := IsFinalOver.exists_extension (π := vertArrows.π₁ q ev d) (endsUnion il)
    hends w (snd _ _ ≫ fst _ _)
    (endsUnion.hom_ext il (fun ε => by
      rw [← Category.assoc (endsUnion.ofEnd il ε), hwe,
        ← Category.assoc (endsUnion.ofEnd il ε), endsUnion.ofEnd_ι, lift_snd_assoc,
        Category.id_comp]
      match ε with
      | 0 => exact hmW₁
      | 1 =>
        change (fst _ _ ≫ v) ≫ _ = _
        rw [Category.assoc, hv, Category.comp_id])
      (by
      rw [← Category.assoc (endsUnion.ofCylinder il), hwc, hg₀₁,
        ← Category.assoc (endsUnion.ofCylinder il), endsUnion.ofCylinder_ι, whiskerLeft_snd_assoc,
        lift_fst, Category.comp_id]))
    (fun m b _ hb => by
      have hlast := last_vertex_fst_eq_one b fun hb' => hb (Or.inl (Or.inl hb'))
      let k := (I ⊗ (∂Δ[n + 1] : SSet.{u})).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2
      have e₁ : (⟨(Δ[1] ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u})) : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b, hends _⟩ :
            (endsUnion il : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd il 1).app _ k :=
        Subtype.ext (Prod.ext (asOrderHom_injective fun _ => hlast) rfl)
      rw [e₁, ← NatTrans.comp_app_apply, hwe]
      exact hfin k.1)
  have hge : ∀ ε, endIncl ε _ ≫ g = ![mW, fst _ _ ≫ v] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι il ε, Category.assoc, hgw, hwe]
  have hgc : (Δ[1] : SSet.{u}) ◁ il ≫ g = g₀ := by
    rw [← endsUnion.ofCylinder_ι il, Category.assoc, hgw, hwc]
  -- the cones and their filler
  let G : (I ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ A :=
    lift (snd _ _) (fst _ _) ≫ g ≫ vertArrows.π₀ q ev d ≫ fst A I
  obtain ⟨Fc, b, hFc, hb, hFc₀, hFc₁⟩ := hlim n G a
    (by
      have : ι₀ ≫ G = endIncl 0 _ ≫ g ≫ vertArrows.π₀ q ev d ≫ fst A I := rfl
      rw [this, ← Category.assoc, hge 0]
      change mW ≫ _ = _
      rw [← Category.assoc, hmW₀, lift_fst])
    (by
      have : ι₁ ≫ G = endIncl 1 _ ≫ g ≫ vertArrows.π₀ q ev d ≫ fst A I := rfl
      rw [this, ← Category.assoc, hge 1, h₁]
      exact Category.assoc _ _ _)
    (by
      have e₂ : il ▷ Δ[1] ≫ G =
          lift (snd _ _) (fst _ _) ≫ (Δ[1] : SSet.{u}) ◁ il ≫ g ≫
            vertArrows.π₀ q ev d ≫ fst A I := rfl
      refine e₂.trans ?_
      rw [reassoc_of% hgc, ← Category.assoc g₀, hg₀₀, lift_fst, ← Category.assoc]
      rfl)
    ha
  -- the square over the filler
  let T : SSet.{u} := I ⊗ Δ[n + 1]
  let i : I ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ T := I ◁ ∂Δ[n + 1].ι
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2
    fun _ _ hxy => Prod.ext (congrArg Prod.fst hxy :) (Subtype.ext (congrArg Prod.snd hxy :))
  let u₀ : Δ[1] ⊗ T ⟶ Y := lift (lift (snd _ _) (fst _ _) ≫ Fc) (snd _ _ ≫ fst _ _) ≫ ev
  let u₁ : Δ[1] ⊗ T ⟶ Y := snd _ _ ≫ fst _ _ ≫ d
  let c : Δ[1] ⊗ (Δ[1] ⊗ (I ⊗ (∂Δ[n + 1] : SSet.{u}))) ⟶ Y :=
    squareSwap _ ≫ vertArrows.arrow g
  obtain ⟨g', hg'u, hg'c, hg'q⟩ := exists_square_desc i ![u₀, u₁] c q
    (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ ι)
    (fun ε => by
      rw [← Category.assoc, whiskerLeft_endIncl_squareSwap]
      match ε with
      | 0 =>
        change _ = _ ≫ u₀
        have e₂ : g ≫ vertArrows.π₀ q ev d ≫ fst A I =
            (Δ[1] : SSet.{u}) ◁ i ≫ lift (snd _ _) (fst _ _) ≫ Fc := by
          have : g ≫ vertArrows.π₀ q ev d ≫ fst A I = lift (snd _ _) (fst _ _) ≫ G := rfl
          rw [this, ← hFc]
          rfl
        have e₃ : g ≫ vertArrows.π₀ q ev d =
            (Δ[1] : SSet.{u}) ◁ i ≫ lift (lift (snd _ _) (fst _ _) ≫ Fc) (snd _ _ ≫ fst _ _) := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, e₂, Category.assoc, lift_fst]
          · rw [Category.assoc, vertArrows.π₀_comp_snd hev hd, hgπ, Category.assoc, lift_snd,
              whiskerLeft_snd_assoc, whiskerLeft_fst]
        rw [vertArrows.endIncl_zero_arrow, reassoc_of% e₃]
      | 1 =>
        change _ = _ ≫ u₁
        rw [vertArrows.endIncl_one_arrow, reassoc_of% hgπ, whiskerLeft_snd_assoc,
          whiskerLeft_fst_assoc])
    (fun ε => by
      rw [whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp]
      match ε with
      | 0 =>
        change u₀ ≫ q = _
        rw [Category.assoc, hev, lift_snd_assoc, Category.assoc]
      | 1 =>
        change u₁ ≫ q = _
        rw [Category.assoc, Category.assoc, hd])
    (by
      rw [Category.assoc, vertArrows.arrow_comp_q hd, reassoc_of% hgπ,
        reassoc_of% (squareSwap_snd_snd (I ⊗ (∂Δ[n + 1] : SSet.{u}))),
        whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc])
  have hvert : ∀ k : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌, k ∈ (endsUnion i).obj (op ⦋0⦌) := fun k => by
    obtain ⟨ε, z, rfl⟩ := exists_endIncl_app_eq k
    exact ((endsUnion.ofEnd i ε).app _ z).2
  obtain ⟨Lf, hLg, hLw, hLq⟩ := exists_lift_homotopy_one (p := q) (endsUnion i) hvert g'
    (vertArrows.arrow (fst I Δ[n + 1] ≫ v)) (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ ι)
    (endsUnion.hom_ext i (fun ε => by
      rw [endIncl_naturality_assoc, hg'u, ← Category.assoc _ (endsUnion i).ι, endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change endIncl 1 T ≫ u₀ = _
        have e₂ : endIncl 1 T ≫ lift (lift (snd _ _) (fst _ _) ≫ Fc) (snd _ _ ≫ fst _ _) =
            fst I Δ[n + 1] ≫ v ≫ vertArrows.π₀ q ev d := by
          have e₄ : endIncl 1 T ≫ lift (snd _ _) (fst _ _) ≫ Fc = ι₁ ≫ Fc := rfl
          rw [comp_lift, e₄, hFc₁, h₁, lift_snd_assoc, Category.id_comp, hv₀, comp_lift,
            Category.comp_id]
        rw [vertArrows.endIncl_zero_arrow, ← Category.assoc, e₂]
        simp only [Category.assoc]
      | 1 =>
        change endIncl 1 T ≫ u₁ = _
        rw [vertArrows.endIncl_one_arrow, lift_snd_assoc, Category.id_comp, Category.assoc,
          reassoc_of% hv])
      (by
      rw [endIncl_naturality_assoc, hg'c, ← Category.assoc _ (endsUnion i).ι,
        endsUnion.ofCylinder_ι, ← Category.assoc, endIncl_squareSwap, ← vertArrows.arrow_comp,
        ← vertArrows.arrow_comp, hge 1]
      refine congrArg _ ?_
      change fst _ _ ≫ v = _
      rw [whiskerLeft_fst_assoc]))
    hg'q
    (by rw [vertArrows.arrow_comp_q hd, Category.assoc, reassoc_of% hv, lift_snd_assoc,
      Category.id_comp])
    (fun m z _ hz => by
      have hlast := last_vertex_fst_eq_one z fun hz' => hz (Or.inl (Or.inl hz'))
      let k := T.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op z.2
      have e₁ : (⟨(Δ[1] ⊗ T : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op z, hvert _⟩ :
            (endsUnion i : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd i 1).app _ k :=
        Subtype.ext (Prod.ext (asOrderHom_injective fun _ => hlast) rfl)
      refine (congrArg (fun z => Nonempty (Edge.mk' (cylinderEdge g' z)).InvStruct) e₁).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hg'u]
      exact ⟨(Edge.InvStruct.invStructId ((fst _ _ ≫ d : T ⟶ Y).app _ k)).ofEq
        (cylinderEdge_snd _ _).symm⟩)
  have hLu : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ Lf = ![u₀, u₁] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, whiskerLeft_comp_assoc, hLg, hg'u]
  refine ⟨b, endIncl 0 _ ≫ Lf, hb, ?_, ?_, ?_, ?_⟩
  · rw [endIncl_naturality_assoc, ← endsUnion.ofCylinder_ι i, whiskerLeft_comp_assoc, hLg, hg'c,
      ← Category.assoc, endIncl_squareSwap, ← vertArrows.arrow_comp, hge 0]
    exact hmWa
  · rw [endIncl_naturality_assoc, hLu 0]
    change endIncl 0 T ≫ u₀ = _
    have e₄ : endIncl 0 T ≫ lift (snd _ _) (fst _ _) ≫ Fc = ι₀ ≫ Fc := rfl
    rw [← Category.assoc, comp_lift, e₄, hFc₀, lift_snd_assoc, Category.id_comp]
  · rw [endIncl_naturality_assoc, hLu 1]
    change endIncl 0 T ≫ u₁ = _
    rw [lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, hLq, lift_snd_assoc, Category.id_comp]


/-- **A limit of final arrows gives a terminal pairing**: the composites of the legs with the
final arrows. -/
theorem exists_isTerminalPairing [InnerFibration q] [Quasicategory S] [Mono ι]
    (hev : ev ≫ q = snd A I ≫ ι) (hd : d ≫ q = ι)
    (v : I ⟶ vertArrows q ev d) (hv : v ≫ vertArrows.π₁ q ev d = 𝟙 I)
    (hfin : ∀ i : I _⦋0⦌, IsFinalOver (vertArrows.π₁ q ev d) (v.app _ i))
    (h : I ⊗ Δ[1] ⟶ A) (e : A _⦋0⦌) (h₀ : ι₀ ≫ h = SSet.const e)
    (h₁ : ι₁ ≫ h = v ≫ vertArrows.π₀ q ev d ≫ fst A I) (hlim : IsFinalCone h e) :
    ∃ g₀ : Δ[1] ⊗ I ⟶ vertArrows q ev d,
      g₀ ≫ vertArrows.π₁ q ev d = snd _ _ ∧
      g₀ ≫ vertArrows.π₀ q ev d ≫ fst A I = lift (snd _ _) (fst _ _) ≫ h ∧
      endIncl 1 I ≫ g₀ = v ∧
      IsTerminalPairing q ι ev d e (vertArrows.arrow (endIncl 0 I ≫ g₀)) := by
  let W₁ : Δ[1] ⊗ I ⟶ Y := lift (lift (snd _ _) (fst _ _) ≫ h) (snd _ _) ≫ ev
  have hv₀ : v ≫ vertArrows.π₀ q ev d = lift (v ≫ vertArrows.π₀ q ev d ≫ fst A I) (𝟙 I) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc]
    · rw [lift_snd, Category.assoc, vertArrows.π₀_comp_snd hev hd, hv]
  have hswap : ∀ ε, endIncl ε I ≫ lift (snd _ _) (fst _ _) =
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    simp
  have he₁ : endIncl 1 I ≫ lift (lift (snd _ _) (fst _ _) ≫ h) (snd _ _) =
      v ≫ vertArrows.π₀ q ev d := by
    rw [hv₀, comp_lift, lift_snd, ← Category.assoc (endIncl 1 I), hswap, ← h₁]
    rfl
  have hWv : endIncl 1 I ≫ W₁ = endIncl 0 I ≫ vertArrows.arrow v := by
    rw [← Category.assoc, he₁, vertArrows.endIncl_zero_arrow, Category.assoc]
  obtain ⟨Q, hQ₀, hQ₁, hQ₂, hQq⟩ := exists_square_of_composable q ι W₁ (vertArrows.arrow v) hWv
    (by rw [Category.assoc, hev, lift_snd_assoc])
    (by rw [vertArrows.arrow_comp_q hd, reassoc_of% hv])
  obtain ⟨g₀, hg₀₀, hg₀₁, hg₀a⟩ := vertArrows.exists_lift (q := q) (f₀ := ev) (f₁ := d)
    (lift (lift (snd _ _) (fst _ _) ≫ h) (snd _ _)) (snd _ _) Q hQ₀
    (by rw [hQ₁, vertArrows.endIncl_one_arrow, reassoc_of% hv])
    (by rw [hQq, hev, lift_snd_assoc])
  have hg₀v : endIncl 1 I ≫ g₀ = v := by
    refine vertArrows.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hg₀₀, he₁]
    · rw [Category.assoc, hg₀₁, lift_snd, hv]
    · rw [vertArrows.arrow_comp, hg₀a, hQ₂]
  have hA : g₀ ≫ vertArrows.π₀ q ev d ≫ fst A I = lift (snd _ _) (fst _ _) ≫ h := by
    rw [← Category.assoc, hg₀₀, lift_fst]
  exact ⟨g₀, hg₀₁, hA, hg₀v,
    isTerminalPairing_of_final hev hd v hv hfin h e h₀ h₁ hlim g₀ hg₀₁ hA hg₀v⟩

end InfinityCat
