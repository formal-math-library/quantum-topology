/-
Homotopy fixed points of a connected simplicial group in a space without high homotopy.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.BarStage
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected

/-!
# Fixed points in a truncated space

Let every vertex of the simplicial group `G` be joined to the unit by an edge, and let it act on
a Kan complex `Y` in which all boundaries of dimension at least `N` have fillers. An equivariant
map on the stage `q` of the universal space extends to a homotopy fixed point once
`N ≤ 2 (q + 1)`. In particular, when boundaries of dimension at least four fill, a vertex whose
orbit map is null-homotopic underlies a homotopy fixed point.

* `FusionFieldTheory.exists_fixedPoint_of_barStage`: the extension.
* `FusionFieldTheory.exists_fixedPoint_of_orbit_homotopic_const`: the criterion for fillers
  from dimension four on.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HigherCat HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)

variable {G Y : SSet.{u}} [GrpObj G] [ModObj G Y]

/-- Fillers of boundaries are lifts against the map to the point. -/
theorem liftsFrom_terminal {N : ℕ}
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ s = F) :
    LiftsFrom (terminal.from Y) N := by
  intro m hm
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨s, hs⟩ := hY m hm a
  exact CommSq.HasLift.mk' { l := s, fac_left := hs, fac_right := terminal.hom_ext _ _ }

/-- **The extension to a homotopy fixed point**: an equivariant map on the stage `q` extends
when boundaries of dimension at least `N ≤ 2 (q + 1)` fill in the Kan complex `Y`. -/
theorem exists_fixedPoint_of_barStage [SSet.KanComplex Y] {N : ℕ}
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hY : ∀ n, N ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ s = F)
    {q : ℕ} (hq : N ≤ 2 * (q + 1)) (f : (barStage G q : SSet.{u}) ⟶ Y) (hf : BarEquivariant f) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌, ∀ x : (barStage G q : SSet.{u}) _⦋0⦌,
      h.1.app (op ⦋0⦌) (𝟙 _) x.1 = f.app (op ⦋0⦌) x := by
  have hstep : ∀ k (φ : {φ : (barStage G (q + k) : SSet.{u}) ⟶ Y // BarEquivariant φ}),
      ∃ φ' : {φ' : (barStage G (q + (k + 1)) : SSet.{u}) ⟶ Y // BarEquivariant φ'},
        SSet.Subcomplex.homOfLE (barStage_le_succ G (q + k)) ≫ φ'.1 = φ.1 := by
    intro k φ
    have hA : HasLiftingProperty
        ((barStage G (q + k)).preimage (barMap G (q + k + 1))).ι (terminal.from Y) := by
      rw [preimage_barStage]
      exact hasLiftingProperty_fatWedge_unionProd _ hG _ _ _ (liftsFrom_terminal hY) (by omega)
    have sq : CommSq ((barStage G (q + k)).fromPreimage (barMap G (q + k + 1)) ≫ φ.1)
        ((barStage G (q + k)).preimage (barMap G (q + k + 1))).ι (terminal.from Y)
        (terminal.from _) := ⟨terminal.hom_ext _ _⟩
    obtain ⟨φ', h₁, h₂⟩ := exists_extend_barStage φ.1 φ.2 sq.lift sq.fac_left
    exact ⟨⟨φ', h₁⟩, h₂⟩
  choose step hstep' using hstep
  let F : ∀ k, {φ : (barStage G (q + k) : SSet.{u}) ⟶ Y // BarEquivariant φ} := fun k =>
    Nat.rec (motive := fun k => {φ : (barStage G (q + k) : SSet.{u}) ⟶ Y // BarEquivariant φ})
      ⟨f, hf⟩ step k
  have compat : ∀ a b, a ≤ b → ∀ (n : SimplexCategoryᵒᵖ) (x : (universalSpace G).obj n)
      (ha : x ∈ (barStage G (q + a)).obj n) (hb : x ∈ (barStage G (q + b)).obj n),
      (F b).1.app n ⟨x, hb⟩ = (F a).1.app n ⟨x, ha⟩ := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact fun n x _ _ => rfl
    | succ b hab ih =>
      intro n x ha hb
      have hb' : x ∈ (barStage G (q + b)).obj n := by
        have hmono : ∀ d, (barStage G (q + a)) ≤ barStage G (q + a + d) := fun d => by
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact ihd.trans (barStage_le_succ G _)
        have := hmono (b - a) n ha
        rwa [show q + a + (b - a) = q + b by omega] at this
      exact (congrArg (fun φ : (barStage G (q + b) : SSet.{u}) ⟶ Y => φ.app n ⟨x, hb'⟩)
        (hstep' b (F b))).trans (ih n x ha hb')
  have hmem : ∀ (k : ℕ) (n : SimplexCategoryᵒᵖ), n.unop.len ≤ k →
      ∀ x : (universalSpace G).obj n, x ∈ (barStage G (q + k)).obj n :=
    fun k n hk x => mem_barStage_of_le G (by omega) x
  let φ : universalSpace G ⟶ Y :=
    { app := fun n => ↾fun x => (F n.unop.len).1.app n ⟨x, hmem _ n le_rfl x⟩
      naturality := fun n m θ => by
        ext x
        change (F m.unop.len).1.app m ⟨(universalSpace G).map θ x, hmem _ m le_rfl _⟩ =
          Y.map θ ((F n.unop.len).1.app n ⟨x, hmem _ n le_rfl x⟩)
        let b := n.unop.len + m.unop.len
        rw [← compat _ b (Nat.le_add_left _ _) m _ (hmem _ m le_rfl _) (hmem b m (by omega) _),
          ← compat _ b (Nat.le_add_right _ _) n x (hmem _ n le_rfl _) (hmem b n (by omega) _)]
        exact NatTrans.naturality_apply (F b).1 θ
          (⟨x, hmem b n (Nat.le_add_right _ _) x⟩ : (barStage G (q + b) : SSet.{u}).obj n) }
  have hφ : IsModHom G φ := (isModHom_iff_smulApp G _ _ φ).2 fun n g x =>
    (F n.unop.len).2 n g ⟨x, hmem _ n le_rfl x⟩
  exact ⟨⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ φ _).2 hφ⟩, fun x => rfl⟩

/-- A null homotopy of the orbit map can be made constant at the unit. -/
theorem exists_rel_homotopy_orbitAt [SSet.KanComplex Y] (y : Y _⦋0⦌)
    (H : G ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ H = SSet.const y)
    (h₁ : SSet.ι₁ ≫ H = orbitAt G y) :
    ∃ H' : G ⊗ (Δ[1] : SSet.{u}) ⟶ Y, SSet.ι₀ ≫ H' = SSet.const y ∧
      SSet.ι₁ ≫ H' = orbitAt G y ∧
      lift (SSet.const (oneApp G (op ⦋0⦌))) (𝟙 _) ≫ H' = SSet.const y := by
  classical
  let c : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1
  have hc : ∀ a : Fin 3, c.toOrderHom a = if a = 0 then 0 else 1 := by decide
  let U := SSet.Subcomplex.unionProd (vertexSubcomplex (oneApp G (op ⦋0⦌)))
    (Λ[2, (0 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex)
  have hy₀ : ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (t : (Δ[1] : SSet.{u}).obj n),
      (∀ a, SSet.stdSimplex.asOrderHom t a = 0) →
        H.app n (g, t) = Y.map (n.unop.const ⦋0⦌ 0).op y := by
    intro n g t ht
    have e : t = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        G ⟶ (Δ[1] : SSet.{u})).app n g := by
      refine SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
      exact (ht a).trans (asOrderHom_const_app 0 n g a).symm
    rw [e]
    exact congrArg (fun ψ => ψ.app n g) h₀
  let sel : ∀ {n : SimplexCategoryᵒᵖ}, G.obj n → (Δ[2] : SSet.{u}).obj n → G.obj n :=
    fun {n} g s => if (1 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom s) then oneApp G n else g
  let cs : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map c
  let F : (U : SSet.{u}) ⟶ Y :=
    { app := fun n => ↾fun z => H.app n (sel z.1.1 z.1.2, cs.app n z.1.2)
      naturality := fun n m θ => by
        ext ⟨⟨g, s⟩, hz⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply H θ _)
        change H.app m (sel (G.map θ g) ((Δ[2] : SSet.{u}).map θ s),
            cs.app m ((Δ[2] : SSet.{u}).map θ s)) =
          H.app m (G.map θ (sel g s), (Δ[1] : SSet.{u}).map θ (cs.app n s))
        rw [← NatTrans.naturality_apply cs θ s]
        by_cases hn : (1 : Fin 3) ∈ Set.range (SSet.stdSimplex.asOrderHom s)
        · by_cases hm : (1 : Fin 3) ∈ Set.range
              (SSet.stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map θ s))
          · simp only [sel, if_pos hn, if_pos hm, map_oneApp]
          · simp only [sel, if_pos hn, if_neg hm, map_oneApp]
            rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz with h | h
            · have h2 : (2 : Fin 3) ∉ Set.range (SSet.stdSimplex.asOrderHom s) := fun h2 =>
                (SSet.mem_horn_iff _ _).1 h (Set.eq_univ_iff_forall.2 fun a => by
                  have key : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
                  rcases key a with rfl | rfl | rfl
                  · exact Or.inr rfl
                  · exact Or.inl hn
                  · exact Or.inl h2)
              have h0 : ∀ a, SSet.stdSimplex.asOrderHom (cs.app m ((Δ[2] : SSet.{u}).map θ s)) a =
                  0 := by
                intro a
                change c.toOrderHom (SSet.stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map θ s) a) = 0
                have hne1 := fun e => hm ⟨a, e⟩
                have hne2 : SSet.stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map θ s) a ≠ 2 :=
                  fun e => h2 ⟨θ.unop.toOrderHom a, e⟩
                have key : ∀ a : Fin 3, a ≠ 1 → a ≠ 2 → c.toOrderHom a = 0 := by decide
                exact key _ hne1 hne2
              rw [hy₀ _ _ _ h0, hy₀ _ _ _ h0]
            · change G.map _ (oneApp G _) = g at h
              rw [← h, map_oneApp, map_oneApp]
        · have hm : (1 : Fin 3) ∉ Set.range
              (SSet.stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map θ s)) :=
            fun ⟨a, ha⟩ => hn ⟨θ.unop.toOrderHom a, ha⟩
          simp only [sel, if_neg hn, if_neg hm] }
  have : HasLiftingProperty U.ι (terminal.from Y) :=
    (SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι 0)) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sq : CommSq F U.ι (terminal.from Y) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hT : ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (s : (Δ[2] : SSet.{u}).obj n)
      (hz : (g, s) ∈ U.obj n), sq.lift.app n (g, s) = H.app n (sel g s, cs.app n s) :=
    fun n g s hz => congrArg (fun ψ : (U : SSet.{u}) ⟶ Y => ψ.app n ⟨(g, s), hz⟩) sq.fac_left
  have hmem : ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (s : (Δ[2] : SSet.{u}).obj n) (b : Fin 3),
      (∀ a, SSet.stdSimplex.asOrderHom s a = b) → (g, s) ∈ U.obj n := by
    intro n g s b hs
    refine (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((SSet.mem_horn_iff _ _).2 ?_))
    intro hu
    have key : ∀ c : Fin 3, ∃ v : Fin 3, v ≠ 0 ∧ v ≠ c := by decide
    obtain ⟨v, hv0, hvb⟩ := key b
    rcases Set.eq_univ_iff_forall.1 hu v with ⟨a, ha⟩ | h
    · exact hvb (ha.symm.trans (hs a))
    · exact hv0 h
  let H' : G ⊗ (Δ[1] : SSet.{u}) ⟶ Y := G ◁ SSet.stdSimplex.δ (0 : Fin 3) ≫ sq.lift
  have hone : ∀ n : SimplexCategoryᵒᵖ,
      (orbitAt G y).app n (oneApp G n) = Y.map (n.unop.const ⦋0⦌ 0).op y := fun n =>
    oneApp_smulApp G Y _
  have hend : ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (t : (Δ[1] : SSet.{u}).obj n),
      (∀ a, SSet.stdSimplex.asOrderHom t a = 1) → H.app n (g, t) = (orbitAt G y).app n g := by
    intro n g t ht
    have e : t = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
        G ⟶ (Δ[1] : SSet.{u})).app n g := by
      refine SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
      exact (ht a).trans (asOrderHom_const_app 1 n g a).symm
    rw [e]
    exact congrArg (fun ψ => ψ.app n g) h₁
  have hδ : ∀ (n : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj n) a,
      SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 3)).app n t) a =
        (SSet.stdSimplex.asOrderHom t a).succ := fun _ _ _ => rfl
  have hvert : ∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (v : Fin 2),
      H'.app n (g, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :
          G ⟶ (Δ[1] : SSet.{u})).app n g) =
        if v = 0 then Y.map (n.unop.const ⦋0⦌ 0).op y else (orbitAt G y).app n g := by
    intro n g v
    set s := (SSet.stdSimplex.δ (0 : Fin 3)).app n
      ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : G ⟶ (Δ[1] : SSet.{u})).app n g) with hs
    have hv : ∀ a, SSet.stdSimplex.asOrderHom s a = v.succ := fun a =>
      (hδ _ _ a).trans (congrArg Fin.succ (asOrderHom_const_app v n g a))
    have h1 : ∀ a, SSet.stdSimplex.asOrderHom (cs.app n s) a = 1 := fun a => by
      change c.toOrderHom (SSet.stdSimplex.asOrderHom s a) = 1
      rw [hv, hc, if_neg (Fin.succ_ne_zero v)]
    refine (hT n g s (hmem n g s v.succ hv)).trans ((hend n _ _ h1).trans ?_)
    rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
    · rw [if_pos rfl]
      refine Eq.trans ?_ (hone n)
      refine congrArg ((orbitAt G y).app n) ?_
      exact if_pos ⟨0, hv 0⟩
    · rw [if_neg (by decide)]
      refine congrArg ((orbitAt G y).app n) ?_
      exact if_neg fun ⟨a, ha⟩ => absurd ((hv a).symm.trans ha) (by decide)
  refine ⟨H', ?_, ?_, ?_⟩
  · ext n g
    exact (hvert n g 0).trans (if_pos rfl)
  · ext n g
    exact (hvert n g 1).trans (if_neg (by decide))
  · ext n t
    have e1 : (SSet.const (oneApp G (op ⦋0⦌)) : (Δ[1] : SSet.{u}) ⟶ G).app n t = oneApp G n :=
      map_oneApp G _
    change H'.app n ((SSet.const (oneApp G (op ⦋0⦌)) : (Δ[1] : SSet.{u}) ⟶ G).app n t, t) = _
    rw [e1]
    refine (hT n _ _ ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr (map_oneApp G _)))).trans ((hend n _ _ fun a => ?_).trans ?_)
    · change c.toOrderHom (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 3)).app n t) a) =
        1
      rw [hδ, hc, if_neg (Fin.succ_ne_zero _)]
    · refine Eq.trans ?_ (hone n)
      refine congrArg ((orbitAt G y).app n) ?_
      simp only [sel]
      split_ifs <;> rfl

/-- **Fixed points in a space without homotopy above dimension two**: if the orbit map of `y` is
homotopic to the constant map and all boundaries of dimension at least four fill, then `y`
underlies a homotopy fixed point. -/
theorem exists_fixedPoint_of_orbit_homotopic_const [SSet.KanComplex Y] (y : Y _⦋0⦌)
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (H : G ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (h₀ : SSet.ι₀ ≫ H = SSet.const y)
    (h₁ : SSet.ι₁ ≫ H = orbitAt G y)
    (hY : ∀ n, 4 ≤ n → ∀ F : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s : Δ[n] ⟶ Y, ∂Δ[n].ι ≫ s = F) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      (homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h = y := by
  obtain ⟨K, k₀, k₁, k⟩ := exists_rel_homotopy_orbitAt y H h₀ h₁
  have hconst : ∀ {n : SimplexCategoryᵒᵖ} (x : (barStage G 0 : SSet.{u}).obj n)
      (i j : Fin (n.unop.len + 1)), x.1 i = x.1 j := by
    rintro n ⟨x, h, α, hx⟩ i j
    exact (hx i).trans ((congrArg h (Subsingleton.elim (α := Fin 1) (α i) (α j))).trans (hx j).symm)
  let f₀ : (barStage G 0 : SSet.{u}) ⟶ Y :=
    { app := fun n => ↾fun x => (orbitAt G y).app n (x.1 0)
      naturality := fun n m θ => by
        ext x
        refine Eq.trans ?_ (NatTrans.naturality_apply (orbitAt G y) θ _)
        exact congrArg ((orbitAt G y).app m) (congrArg (G.map θ) (hconst x _ 0)) }
  have hf₀ : BarEquivariant f₀ := fun n g x => mulApp_smulApp G Y g (x.1 0) _
  let ev : powSSet G 1 ⟶ G := { app := fun n => ↾fun w => w 0, naturality := fun _ _ _ => rfl }
  let ψ : powSSet G 1 ⊗ (Δ[1] : SSet.{u}) ⟶ Y := ev ▷ _ ≫ K
  have hψ : ((barStage G 0).preimage (barMap G 1)).ι ≫ ψ =
      (barStage G 0).fromPreimage (barMap G 1) ≫ f₀ := by
    ext n ⟨w, hw⟩
    change K.app n (w.1 0, w.2) =
      (orbitAt G y).app n (barProd G w.1 (SSet.stdSimplex.asOrderHom w.2 0))
    have hw' : w ∈ (SSet.Subcomplex.unionProd (fatWedge (oneApp G (op ⦋0⦌)) 1)
        ∂Δ[1]).obj n := by
      rw [← preimage_barStage]
      exact hw
    have hone : (orbitAt G y).app n (oneApp G n) = Y.map (n.unop.const ⦋0⦌ 0).op y :=
      oneApp_smulApp G Y _
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ w).1 hw' with h | ⟨i, hi⟩
    · have hv : ∀ a b, SSet.stdSimplex.asOrderHom w.2 a = SSet.stdSimplex.asOrderHom w.2 b :=
        fun a b => by
          by_contra hne
          refine h fun c => ?_
          have key : ∀ u v c : Fin 2, u ≠ v → u = c ∨ v = c := by decide
          rcases key _ _ c hne with e | e
          · exact ⟨a, e⟩
          · exact ⟨b, e⟩
      obtain ⟨v, hv0⟩ : ∃ v, SSet.stdSimplex.asOrderHom w.2 0 = v := ⟨_, rfl⟩
      have e : w.2 = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :
          G ⟶ (Δ[1] : SSet.{u})).app n (w.1 0) := by
        refine SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
        exact ((hv a 0).trans hv0).trans (asOrderHom_const_app v n (w.1 0) a).symm
      rw [hv0, e]
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl
      · rw [barProd_zero G w.1]
        exact (congrArg (fun φ => φ.app n (w.1 0)) k₀).trans hone.symm
      · rw [show barProd G w.1 1 = w.1 0 from
          (barProd_succ G w.1 0).trans (oneApp_mulApp G _)]
        exact congrArg (fun φ => φ.app n (w.1 0)) k₁
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      change G.map _ (oneApp G _) = w.1 0 at hi
      have e : ∀ j : Fin 2, barProd G w.1 j = oneApp G n := by
        intro j
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
        · rfl
        · exact (barProd_succ G w.1 0).trans ((oneApp_mulApp G _).trans (hi.symm.trans
            (map_oneApp G _)))
      rw [e, hone, ← hi]
      exact congrArg (fun φ => φ.app n w.2) k
  obtain ⟨f₁, hf₁, hres⟩ := exists_extend_barStage f₀ hf₀ ψ hψ
  obtain ⟨h, hh⟩ := exists_fixedPoint_of_barStage hG hY (q := 1) le_rfl f₁ hf₁
  have hu : (fun _ => oneApp G (op ⦋0⦌) : (universalSpace G) _⦋0⦌) ∈ (barStage G 0).obj _ :=
    mem_barStage_of_le G le_rfl _
  refine ⟨h, (homotopyFixedPoints.forget_app_apply G Y _ h).trans
    ((hh ⟨_, barStage_le_succ G 0 _ hu⟩).trans ?_)⟩
  refine (congrArg (fun φ : (barStage G 0 : SSet.{u}) ⟶ Y => φ.app (op ⦋0⦌) ⟨_, hu⟩) hres).trans ?_
  exact (orbitAt_app_zero y _).trans (oneApp_smulApp G Y y)

end FusionFieldTheory
