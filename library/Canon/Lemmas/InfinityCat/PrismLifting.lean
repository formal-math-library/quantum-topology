import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.InitialHorn
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Lifting homotopies relative to a simplicial subset

For an inner fibration `p : E ⟶ S`, a homotopy given on a simplicial subset `A` with all the
vertices extends over a given homotopy in the base from either end:

* from the end `0`, when the edges over the first vertices of the new simplices are
  `p`-coCartesian (`InfinityCat.exists_lift_homotopy_zero`);
* from the end `1`, when the edges over the last vertices of the new simplices are invertible and
  the base is a quasicategory (`InfinityCat.exists_lift_homotopy_one`).

For a prism this is Lurie, *Higher topos theory*, the proof of Proposition 2.4.1.8 and its dual.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open Subcomplex in
/-- In the pairing for `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])` the simplex of every cell meets all
the vertices of `Δ[n]`. -/
theorem cell_map_snd_surjective (n : ℕ)
    (f : (prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing.RankFunction ℕ) {j : ℕ}
    (c : f.Cell j) (i : Fin (n + 1)) :
    ∃ l : Fin (c.dim + 2), (SSet.yonedaEquiv c.map).2 l = i := by
  obtain ⟨y, hy⟩ := c
  obtain ⟨s, rfl⟩ := (prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).equivII.surjective y
  have hm := (prodStdSimplex.pairingCore.{u} (0 : Fin 1) n).pairing_simplex_equivII s
  have hmap : Pairing.RankFunction.Cell.map (f := f)
      ⟨(prodStdSimplex.pairingCore 0 n).equivII s, hy⟩ =
        SSet.yonedaEquiv.symm ((prodStdSimplex.pairingCore 0 n).simplex s) :=
    congrArg SSet.yonedaEquiv.symm hm
  obtain ⟨l, hl⟩ := prodStdSimplex.pairingCore.mem_range_right s.x s.hd i
  exact ⟨l, (congrArg (fun z : (Δ[1] ⊗ Δ[n] : SSet.{u}) _⦋_⦌ => z.2 l)
    ((congrArg SSet.yonedaEquiv hmap).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _))).trans hl⟩

variable {E S : SSet.{u}} {p : E ⟶ S}

open Subcomplex in
/-- An inner fibration lifts against `(Λ[1, 0] ⊗ Δ[n + 1]) ∪ (Δ[1] ⊗ ∂Δ[n + 1]) ⊆ Δ[1] ⊗ Δ[n + 1]`
as soon as horns of dimension at most `n + 2` with the edge over the vertex `0` as first edge
lift. -/
theorem exists_lift_prism_zero [InnerFibration p] (n : ℕ)
    (u : (unionProd.{u} Λ[1, 0] ∂Δ[n + 1] : SSet.{u}) ⟶ E) (v : Δ[1] ⊗ Δ[n + 1] ⟶ S)
    (huv : u ≫ p = (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι ≫ v)
    (hedge : ∀ m ≤ n, LiftsInitialHorn p m (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ u))) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ E, (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι ≫ l = u ∧ l ≫ p = v := by
  let f := (prodStdSimplex.pairingCore.{u} (0 : Fin 1) (n + 1)).pairing.rankFunction
  refine f.exists_lift_of_cells p u v huv fun j c l hl₁ hl₂ ↦ ?_
  have hw : (c.mapHorn ≫ l) ≫ p = c.horn.ι ≫ c.map ≫ v := by
    rw [Category.assoc, hl₂, Pairing.RankFunction.Cell.mapHorn_ι_assoc]
  have hlast := prodStdSimplex.cell_index_ne_last (n + 1) f c
  by_cases h0 : c.index = 0
  swap
  · have : HasLiftingProperty (Λ[c.dim + 1, c.index] : (Δ[c.dim + 1] : SSet.{u}).Subcomplex).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions (Fin.pos_of_ne_zero h0)
        (Fin.lt_last_iff_ne_last.2 hlast))
    have sq : CommSq (c.mapHorn ≫ l) c.horn.ι p (c.map ≫ v) := ⟨hw⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  -- the vertices `0` and `1` of such a cell lie over one vertex, which is the vertex `0`
  obtain ⟨-, -, w3⟩ := prodStdSimplex.cell_map_app_of_index_eq_zero (n + 1) f c h0
    (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (n := c.dim + 1) 0 1 (Fin.zero_le _)))
    rfl rfl
  have hval : ∀ k : Fin 2,
      (c.map.app _ (stdSimplex.objEquiv.symm
          (SimplexCategory.mkOfLe (n := c.dim + 1) 0 1 (Fin.zero_le _)))).2 k =
        (SSet.yonedaEquiv c.map).2 (Fin.cases 0 (fun _ => 1) k) := fun k => by
    have h : c.map.app _ (stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLe (n := c.dim + 1) 0 1 (Fin.zero_le _))) =
          (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map
            (SimplexCategory.mkOfLe (n := c.dim + 1) 0 1 (Fin.zero_le _)).op
            (SSet.yonedaEquiv c.map) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply c.map]
      exact yonedaEquiv_symm_app_objEquiv_symm _ _
    rw [h]
    fin_cases k <;> rfl
  rw [hval 0, hval 1] at w3
  change (SSet.yonedaEquiv c.map).2 0 = (SSet.yonedaEquiv c.map).2 1 at w3
  have hzero : (SSet.yonedaEquiv c.map).2 0 = 0 := by
    obtain ⟨l, hl⟩ := cell_map_snd_surjective (n + 1) f c 0
    exact le_antisymm ((stdSimplex.monotone_apply _ (Fin.zero_le l)).trans hl.le) (Fin.zero_le _)
  obtain ⟨m, hm⟩ : ∃ m, c.dim = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hd => by
    obtain ⟨l, hl⟩ := cell_map_snd_surjective (n + 1) f c 1
    have hl' : l = 0 ∨ l = 1 := by
      rcases l with ⟨l, hl₀⟩
      rcases Nat.eq_zero_or_pos l with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by simp; omega))
    have : (SSet.yonedaEquiv c.map).2 l = 0 := by
      rcases hl' with h | h <;> rw [h]
      · exact hzero
      · exact w3.symm.trans hzero
    rw [hl] at this
    exact absurd (congrArg Fin.val this) (by simp)
  have hmn : m ≤ n := by
    have hc : c.dim + 1 < 1 + (n + 1) + 1 := SSet.dim_lt_of_nonDegenerate _
      ⟨_, ((prodStdSimplex.pairingCore.{u} (0 : Fin 1) (n + 1)).pairing.p c.s).val.cast
        ((prodStdSimplex.pairingCore.{u} (0 : Fin 1) (n + 1)).pairing.isUniquelyCodimOneFace
          c.s).dim_eq |>.nonDegenerate⟩ _
    omega
  have main : ∀ (d : ℕ) (i : Fin (d + 2)), i = 0 → d = m + 1 →
      ∀ (σ₀ : (Λ[d + 1, i] : SSet.{u}) ⟶ E) (τ : Δ[d + 1] ⟶ S), σ₀ ≫ p = Λ[d + 1, i].ι ≫ τ →
      (∀ x : (Λ[d + 1, i] : SSet.{u}) _⦋1⦌, x.1 0 = 0 → x.1 1 = 1 →
        LiftsInitialHorn p m (σ₀.app _ x)) →
      ∃ σ : Δ[d + 1] ⟶ E, Λ[d + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
    rintro d i rfl rfl σ₀ τ h he
    exact he (hornInitialEdge m) rfl rfl σ₀ τ h rfl
  refine main c.dim c.index h0 hm _ _ hw fun x hx0 hx1 => ?_
  obtain ⟨w1, w2, w3'⟩ :=
    prodStdSimplex.cell_map_app_of_index_eq_zero (n + 1) f c h0 x.1 hx0 hx1
  have hx2 : (c.map.app _ x.1).2 0 = 0 := by
    have h : c.map.app _ x.1 = (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv x.1).op
        (SSet.yonedaEquiv c.map) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply c.map,
        ← stdSimplex.objEquiv.symm_apply_apply x.1]
      exact yonedaEquiv_symm_app_objEquiv_symm _ _
    rw [h]
    change (SSet.yonedaEquiv c.map).2 (x.1 0) = 0
    rw [hx0]
    exact hzero
  have key : (c.mapHorn ≫ l).app _ x = SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1] ≫ u) := by
    rw [← hl₁, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
    refine congrArg (l.app _) (Subtype.ext ?_)
    change c.map.app _ x.1 =
      ((lift (𝟙 Δ[1]) (const (boundaryVertex n 0)) ≫ unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]) ≫
        (unionProd.{u} Λ[1, 0] ∂Δ[n + 1]).ι).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
    refine Prod.ext (stdSimplex.ext _ _ fun i ↦ ?_) (stdSimplex.ext _ _ fun i ↦ ?_)
    · fin_cases i
      · exact w1
      · exact w2
    · fin_cases i
      · exact hx2
      · exact w3'.symm.trans hx2
  rw [key]
  exact hedge m hmn

/-- A homotopy given on a simplicial subset with all the vertices, and a map on the end `ε`,
extend over a homotopy in the base as soon as they do on every new simplex, the boundary and the
components at its vertices being prescribed. -/
theorem exists_lift_homotopy_of_cells (ε : Fin 2) {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ E) (w : B ⟶ E)
    (v : Δ[1] ⊗ B ⟶ S)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ A.ι ≫ v)
    (hfill : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∀ a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ E,
        lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ a =
          ∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm b ≫ w →
        a ≫ p = Δ[1] ◁ (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm b) ≫ v →
        (∀ i : Fin (n + 2), lift (𝟙 Δ[1]) (const (boundaryVertex n i)) ≫ a =
          lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
            ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b, hA _⟩) ≫ g) →
        ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ E, Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧
          lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ l = SSet.yonedaEquiv.symm b ≫ w ∧
            l ≫ p = Δ[1] ◁ SSet.yonedaEquiv.symm b ≫ v) :
    ∃ l : Δ[1] ⊗ B ⟶ E, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 B) ≫ l = w ∧ l ≫ p = v := by
  let ev : (ihom (Δ[1] : SSet.{u})).obj E ⟶ E :=
    lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ (ihom.ev Δ[1]).app E
  let π : (ihom (Δ[1] : SSet.{u})).obj E ⟶ E ⊗ (ihom (Δ[1] : SSet.{u})).obj S :=
    lift ev ((ihom Δ[1]).map p)
  have hev : ∀ {Y : SSet.{u}} (a : Y ⟶ (ihom Δ[1]).obj E), a ≫ ev =
      lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 Y) ≫ MonoidalClosed.uncurry a := fun {Y} a => by
    rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id]
  -- a map to the simplicial set of homotopies over a pair is a homotopy over it
  have hπ : ∀ {Y : SSet.{u}} (a : Y ⟶ (ihom Δ[1]).obj E) (w' : Y ⟶ E) (v' : Δ[1] ⊗ Y ⟶ S),
      a ≫ π = lift w' (MonoidalClosed.curry v') ↔
        lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 Y) ≫ MonoidalClosed.uncurry a = w' ∧
          MonoidalClosed.uncurry a ≫ p = v' := fun {Y} a w' v' => by
    rw [comp_lift, hev]
    constructor
    · intro h
      have h₁ := h =≫ fst _ _
      have h₂ := h =≫ snd _ _
      rw [lift_fst, lift_fst] at h₁
      rw [lift_snd, lift_snd] at h₂
      exact ⟨h₁, by rw [← MonoidalClosed.uncurry_natural_right, h₂, MonoidalClosed.uncurry_curry]⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, ← h₂, MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
  obtain ⟨F, hF, hFv⟩ := SSet.EdgeExtension.exists_lift_of_boundaries π hA (MonoidalClosed.curry g)
    (lift w (MonoidalClosed.curry v))
    (by rw [comp_lift A.ι w, ← MonoidalClosed.curry_natural_left, hπ, MonoidalClosed.uncurry_curry]
        exact ⟨hgw, hgv⟩)
    fun n b hb hbA a ha hvert => by
      rw [← Category.assoc, comp_lift (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm b) w,
        ← MonoidalClosed.curry_natural_left, hπ, Category.assoc] at ha
      obtain ⟨l, hl₁, hl₂, hl₃⟩ := hfill n b hb hbA (MonoidalClosed.uncurry a) ha.1 ha.2
        fun i => by
          refine (SSet.EdgeExtension.lift_const_uncurry a _).trans (Eq.trans ?_
            (congrArg (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
              ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b, hA _⟩) ≫ ·)
              (MonoidalClosed.uncurry_curry g)))
          refine Eq.trans ?_ (SSet.EdgeExtension.lift_const_uncurry (MonoidalClosed.curry g) _).symm
          exact congrArg (fun z => lift (𝟙 Δ[1]) (const z) ≫ (ihom.ev Δ[1]).app E) (hvert i)
      refine ⟨MonoidalClosed.curry l, ?_, ?_⟩
      · rw [← MonoidalClosed.curry_natural_left, hl₁, MonoidalClosed.curry_uncurry]
      · rw [comp_lift (SSet.yonedaEquiv.symm b) w, ← MonoidalClosed.curry_natural_left, hπ,
          MonoidalClosed.uncurry_curry]
        exact ⟨hl₂, hl₃⟩
  obtain ⟨h₁, h₂⟩ := (hπ F w v).1 hFv
  refine ⟨MonoidalClosed.uncurry F, ?_, h₁, h₂⟩
  rw [← MonoidalClosed.uncurry_natural_left, hF, MonoidalClosed.uncurry_curry]

open Subcomplex in
/-- The union `(Λ[1, ε] ⊗ T) ∪ (Δ[1] ⊗ A)` receives a map given by its two parts. -/
theorem exists_desc_unionProd {T : SSet.{u}} (A : T.Subcomplex) (ε : Fin 2)
    (hε : (Λ[1, ε] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.symm ε))
    (a : Δ[1] ⊗ (A : SSet.{u}) ⟶ E) (w : T ⟶ E) (v : Δ[1] ⊗ T ⟶ S)
    (haw : lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ a = A.ι ≫ w)
    (hav : a ≫ p = Δ[1] ◁ A.ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 T) ≫ v) :
    ∃ u : (unionProd Λ[1, ε] A : SSet.{u}) ⟶ E,
      unionProd.ι₁ Λ[1, ε] A ≫ u = a ∧ unionProd.ι₂ Λ[1, ε] A ≫ u = snd _ _ ≫ w ∧
        u ≫ p = (unionProd Λ[1, ε] A).ι ≫ v := by
  have hw : ∀ Y : SSet.{u}, (Λ[1, ε] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ Y =
      snd (Λ[1, ε] : SSet.{u}) Y ≫ lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 Y) := fun Y => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, hε, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  let u : (unionProd Λ[1, ε] A : SSet.{u}) ⟶ E :=
    (unionProd.isPushout Λ[1, ε] A).desc a (snd _ _ ≫ w) (by
      rw [whiskerLeft_snd_assoc, hw, Category.assoc, haw])
  refine ⟨u, (unionProd.isPushout _ _).inl_desc _ _ _, (unionProd.isPushout _ _).inr_desc _ _ _,
    (unionProd.isPushout Λ[1, ε] A).hom_ext ?_ ?_⟩
  · rw [(unionProd.isPushout _ _).inl_desc_assoc, hav, unionProd.ι₁_ι_assoc]
  · rw [(unionProd.isPushout _ _).inr_desc_assoc, unionProd.ι₂_ι_assoc, hw, Category.assoc,
      Category.assoc, hwv]

/-- From the end `0`: a homotopy given on a simplicial subset with all the vertices extends over
a homotopy in the base when the edges over the first vertices of the new simplices are
coCartesian. -/
theorem exists_lift_homotopy_zero [InnerFibration p] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ E) (w : B ⟶ E)
    (v : Δ[1] ⊗ B ⟶ S)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ A.ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) ≫ g))) :
    ∃ l : Δ[1] ⊗ B ⟶ E, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ l = w ∧ l ≫ p = v := by
  refine exists_lift_homotopy_of_cells 0 A hA g w v hgw hgv fun n b hb hbA a ha₀ hav hvert => ?_
  obtain ⟨u, hu₁, hu₂, huv⟩ := exists_desc_unionProd ∂Δ[n + 1] 0 horn_one_zero_ι a
    (SSet.yonedaEquiv.symm b ≫ w) (Δ[1] ◁ SSet.yonedaEquiv.symm b ≫ v) ha₀
    (by rw [hav, MonoidalCategory.whiskerLeft_comp, Category.assoc])
    (by rw [Category.assoc, hwv, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id])
  obtain ⟨l, hlu, hlv⟩ := exists_lift_prism_zero n u _ huv
    (fun m _ => by rw [hu₁, hvert 0]; exact (hedge n b hb hbA).liftsInitialHorn m)
  refine ⟨l, ?_, ?_, hlv⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, hlu, hu₁]
  · have h := lift (const hornZeroVertex) (𝟙 (Δ[n + 1] : SSet.{u})) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← hlu, Subcomplex.unionProd.ι₂_ι_assoc,
      lift_whiskerRight_assoc, const_comp] at h
    exact h

/-- From the end `1`: a homotopy given on a simplicial subset with all the vertices extends over
a homotopy in a quasicategory when the edges over the last vertices of the new simplices are
invertible. -/
theorem exists_lift_homotopy_one [InnerFibration p] [Quasicategory S] {B : SSet.{u}}
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ E)
    (w : B ⟶ E) (v : Δ[1] ⊗ B ⟶ S)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ A.ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → Nonempty (Edge.mk' (SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩) ≫ g))).InvStruct) :
    ∃ l : Δ[1] ⊗ B ⟶ E, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l = w ∧ l ≫ p = v := by
  refine exists_lift_homotopy_of_cells 1 A hA g w v hgw hgv fun n b hb hbA a ha₁ hav hvert => ?_
  obtain ⟨u, hu₁, hu₂, huv⟩ := exists_desc_unionProd ∂Δ[n + 1] 1 horn_one_one_ι a
    (SSet.yonedaEquiv.symm b ≫ w) (Δ[1] ◁ SSet.yonedaEquiv.symm b ≫ v) ha₁
    (by rw [hav, MonoidalCategory.whiskerLeft_comp, Category.assoc])
    (by rw [Category.assoc, hwv, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id])
  obtain ⟨l, hlu, hlv⟩ := SSet.EdgeExtension.exists_lift_prism u _ huv fun x hx₀ hx₁ hx₂ => by
    have hx : x = (lift (𝟙 Δ[1]) (const (boundaryVertex n (Fin.last (n + 1)))) ≫
        Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1]).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
      refine Subtype.ext (Prod.ext (stdSimplex.ext _ _ fun i => ?_)
        (stdSimplex.ext _ _ fun i => hx₂ i))
      fin_cases i
      exacts [hx₀, hx₁]
    have h := hedge n b hb hbA
    rw [← hvert, ← hu₁] at h
    rw [hx]
    exact h
  refine ⟨l, ?_, ?_, hlv⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc]
    exact (congrArg (_ ≫ ·) hlu).trans hu₁
  · have h := lift (const hornOneVertex) (𝟙 (Δ[n + 1] : SSet.{u})) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← hlu] at h
    refine Eq.trans ?_ h
    ext m z
    rfl

end InfinityCat
