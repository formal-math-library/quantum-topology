import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique

/-!
# Linking two coCartesian lifts of an edge

Two coCartesian lifts of an edge `g` of the base with one start are linked by a square over it
that starts constantly; its end is the comparison edge of their targets, over a constant one.
Links of the lifts at the two ends of a family of arrows extend to a family of squares: the
transports of the family by two coCartesian homotopies differ by the comparisons at its ends.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_transportLink`: links exist, with invertible ends.
* `InfinityCat.IsCoCartesianFibration.exists_square_of_links`: the squares of a family.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S P T T₀ W Z : SSet.{u}} {p : X ⟶ S}

namespace endsUnion

/-- Maps out of the product of the union with `W` are determined by the three parts. -/
theorem hom_ext_whiskerRight (i : T₀ ⟶ T) {f g : (endsUnion i : SSet.{u}) ⊗ W ⟶ Z}
    (h : ∀ ε, ofEnd i ε ▷ W ≫ f = ofEnd i ε ▷ W ≫ g)
    (h' : ofCylinder i ▷ W ≫ f = ofCylinder i ▷ W ≫ g) : f = g := by
  ext d ⟨z, w⟩
  rcases cases i z with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact congrArg (fun o : T ⊗ W ⟶ Z => o.app d (a, w)) (h 0)
  · exact congrArg (fun o : T ⊗ W ⟶ Z => o.app d (a, w)) (h 1)
  · exact congrArg (fun o : ((Δ[1] : SSet.{u}) ⊗ T₀) ⊗ W ⟶ Z => o.app d (a, w)) h'

/-- Maps out of the product of `W` with the union are determined by the three parts. -/
theorem hom_ext_whiskerLeft (i : T₀ ⟶ T) {f g : W ⊗ (endsUnion i : SSet.{u}) ⟶ Z}
    (h : ∀ ε, W ◁ ofEnd i ε ≫ f = W ◁ ofEnd i ε ≫ g)
    (h' : W ◁ ofCylinder i ≫ f = W ◁ ofCylinder i ≫ g) : f = g := by
  ext d ⟨w, z⟩
  rcases cases i z with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact congrArg (fun o : W ⊗ T ⟶ Z => o.app d (w, a)) (h 0)
  · exact congrArg (fun o : W ⊗ T ⟶ Z => o.app d (w, a)) (h 1)
  · exact congrArg (fun o : W ⊗ ((Δ[1] : SSet.{u}) ⊗ T₀) ⟶ Z => o.app d (w, a)) h'

end endsUnion

/-- `L` links the lifts `h` and `h'` of `g`: over `g` it runs from `h` to `h'`, constantly at the
start. -/
abbrev IsTransportLink (p : X ⟶ S) (g : Δ[1] ⟶ S) (h h' : Δ[1] ⟶ X)
    (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) : Prop :=
  L ≫ p = snd _ _ ≫ g ∧
    ι₀ ≫ L = SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0)) ∧
      endIncl 0 (Δ[1] : SSet.{u}) ≫ L = h ∧ endIncl 1 (Δ[1] : SSet.{u}) ≫ L = h'

/-- A vertical end of a link lies over the end of the edge. -/
theorem IsTransportLink.ι₁_comp {g : Δ[1] ⟶ S} {h h' : Δ[1] ⟶ X}
    {L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hL : IsTransportLink p g h h' L) :
    (ι₁ ≫ L) ≫ p = SSet.const (g.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [Category.assoc, hL.1, ι₁_snd_assoc, const_comp]

/-- **Two coCartesian lifts with one start are linked**, by a square whose end is invertible. -/
theorem IsCoCartesianFibration.exists_transportLink [Quasicategory S]
    (hp : IsCoCartesianFibration p) (g : Δ[1] ⟶ S) (h h' : Δ[1] ⟶ X) (hh : h ≫ p = g)
    (hh' : h' ≫ p = g)
    (h₀ : h'.app _ (stdSimplex.obj₀Equiv.symm 0) = h.app _ (stdSimplex.obj₀Equiv.symm 0))
    (hc : IsCoCartesianEdge p (SSet.yonedaEquiv h))
    (hc' : IsCoCartesianEdge p (SSet.yonedaEquiv h')) :
    ∃ L, IsTransportLink p g h h' L ∧ X.IsInvertibleEdge (SSet.yonedaEquiv (ι₁ ≫ L)) := by
  have := hp.1
  let i := (endsUnion (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι).ι
  let pt : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have botExt : ∀ {Z : SSet.{u}} (a b : ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Z),
      a = b := fun a b => by ext n z; exact z.2.elim
  let w : Fin 2 → (Δ[1] ⟶ X) := ![h, h']
  have hw : ∀ ε, w ε ≫ p = g ∧
      (w ε).app _ (stdSimplex.obj₀Equiv.symm 0) = h.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      IsCoCartesianEdge p (SSet.yonedaEquiv (w ε)) := fun ε => by
    fin_cases ε
    exacts [⟨hh, rfl, hc⟩, ⟨hh', h₀, hc'⟩]
  obtain ⟨φ, hφ, -⟩ := endsUnion.exists_desc (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (fun ε => MonoidalClosed.curry (fst _ (Δ[0] : SSet.{u}) ≫ w ε))
    (snd _ _ ≫ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ≫
      MonoidalClosed.curry (fst _ (Δ[0] : SSet.{u}) ≫ w 0))
    (fun ε => botExt _ _)
  let G : _ ⊗ (Δ[1] : SSet.{u}) ⟶ X := (β_ _ _).hom ≫ MonoidalClosed.uncurry φ
  have hG : ∀ ε, endsUnion.ofEnd (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ε ▷ Δ[1] ≫ G =
      snd _ _ ≫ w ε := fun ε => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hφ, MonoidalClosed.uncurry_curry, braiding_hom_fst_assoc]
  obtain ⟨M, hMp, hMi, hM₀, hMc⟩ := hp.exists_coCartesian_homotopy_of_mono i
    (SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0))) (snd _ _ ≫ g) G
    (by rw [const_comp, ι₀_snd_assoc, const_comp, ← hh]; rfl)
    (endsUnion.hom_ext_whiskerRight _ (fun ε => by
        rw [← Category.assoc, hG, Category.assoc, (hw ε).1, whiskerRight_snd_assoc,
          whiskerRight_snd_assoc])
      (by ext d ⟨⟨_, z⟩, _⟩; exact z.2.elim))
    (endsUnion.hom_ext _ (fun ε => by
      rw [← ι₀_comp_assoc, hG, ι₀_snd_assoc, const_comp, comp_const, comp_const, (hw ε).2.1])
      (by ext d ⟨_, z⟩; exact z.2.elim))
    (fun k => by
      obtain ⟨ε, c, rfl⟩ | ⟨⟨_, c⟩, -⟩ := endsUnion.vertex_cases (k := k)
      · rw [← const_comp (X := (Δ[1] : SSet.{u})), ← lift_whiskerRight_assoc, hG, lift_snd_assoc,
          Category.id_comp]
        exact (hw ε).2.2
      · exact c.2.elim)
  let L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := pt ▷ Δ[1] ≫ M
  have hend : ∀ ε : Fin 2, endIncl ε (Δ[1] : SSet.{u}) ≫ L = w ε := fun ε => by
    have e : endIncl ε (Δ[1] : SSet.{u}) ≫ pt ▷ Δ[1] =
        lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ endIncl ε (Δ[0] : SSet.{u}) ▷ Δ[1] :=
      CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [pt, comp_const])
          (stdSimplex.isTerminalObj₀.hom_ext _ _))
        (by simp [pt])
    simp only [L]
    rw [reassoc_of% e, ← endsUnion.ofEnd_ι, comp_whiskerRight_assoc, hMi, hG, lift_snd_assoc,
      Category.id_comp]
  refine ⟨L, ⟨?_, ?_, hend 0, hend 1⟩, ?_⟩
  · rw [Category.assoc, hMp, whiskerRight_snd_assoc]
  · rw [ι₀_comp_assoc, hM₀, comp_const]
  · let e : ((Δ[1] : SSet.{u}) ⊗ Δ[0] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv pt
    have hconst : ∀ {Y : SSet.{u}} (x : Y _⦋0⦌),
        (SSet.const x : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ Y).app _ e = Y.σ 0 x := fun {Y} x =>
      congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => Y.map r.op x) (Subsingleton.elim _ _)
    have key : IsCoCartesianEdge p ((ι₁ ≫ M).app _ e) := by
      refine isCoCartesianEdge_app_end hp.1 M e ?_ hMc
      rw [hM₀]
      have hdeg : (SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0)) :
          (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ X).app _ e = X.σ 0 (h.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
        hconst _
      rw [hdeg]
      exact isCoCartesianEdge_σ hp.1 _
    have hv : SSet.yonedaEquiv (ι₁ ≫ L) = (ι₁ ≫ M).app _ e := by
      rw [← SSet.yonedaEquiv_comp, ι₁_comp_assoc]
    have hdeg : p.app _ ((ι₁ ≫ M).app _ e) =
        S.σ 0 (g.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      rw [← NatTrans.comp_app_apply, Category.assoc, hMp, ι₁_snd_assoc, const_comp]
      exact hconst _
    rw [hv]
    obtain ⟨I⟩ := key.invStruct_of_degenerate hdeg
    exact ⟨I⟩

/-- **The squares of a family.**  If the transports `h`, `h'` of a family of arrows have the same
start and constant lifts at the two ends of the arrows, linked by `L ε`, their ends bound squares
over the constant base whose other sides are the ends of the links. -/
theorem IsCoCartesianFibration.exists_square_of_links [Quasicategory S]
    (hp : IsCoCartesianFibration p) {g : Δ[1] ⟶ S}
    (h h' : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ X) (hh : h ≫ p = snd _ _ ≫ g)
    (hh' : h' ≫ p = snd _ _ ≫ g) (h₀ : ι₀ ≫ h' = ι₀ ≫ h) (l l' : Fin 2 → (Δ[1] ⟶ X))
    (hl : ∀ ε, endIncl ε P ▷ Δ[1] ≫ h = snd _ _ ≫ l ε)
    (hl' : ∀ ε, endIncl ε P ▷ Δ[1] ≫ h' = snd _ _ ≫ l' ε)
    (hlc : ∀ ε, IsCoCartesianEdge p (SSet.yonedaEquiv (l ε)))
    (hlc' : ∀ ε, IsCoCartesianEdge p (SSet.yonedaEquiv (l' ε)))
    (L : Fin 2 → ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X))
    (hL : ∀ ε, IsTransportLink p g (l ε) (l' ε) (L ε)) :
    ∃ C : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ P) ⟶ X,
      C ≫ p = SSet.const (g.app _ (stdSimplex.obj₀Equiv.symm 1)) ∧
      endIncl 0 _ ≫ C = ι₁ ≫ h ∧ endIncl 1 _ ≫ C = ι₁ ≫ h' ∧
      ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε P ≫ C = fst _ _ ≫ ι₁ ≫ L ε := by
  let K : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ P
  let b := (⊥ : P.Subcomplex).ι
  let i := (endsUnion b).ι
  have botExt : ∀ {Z : SSet.{u}} (a b : ((⊥ : P.Subcomplex) : SSet.{u}) ⟶ Z), a = b :=
    fun a b => by ext n z; exact z.2.elim
  let V : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  obtain ⟨φ, hφ, -⟩ := endsUnion.exists_desc b
    (fun ε => MonoidalClosed.curry (fst V P ≫ L ε))
    (snd _ _ ≫ b ≫ MonoidalClosed.curry (fst V P ≫ L 0)) (fun ε => botExt _ _)
  let U : SSet.{u} := (endsUnion b : SSet.{u})
  let c : ((Δ[1] : SSet.{u}) ⊗ U) ⊗ Δ[1] ⟶ X :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ MonoidalClosed.uncurry φ
  have hc : ∀ ε, ((Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd b ε) ▷ Δ[1] ≫ c =
      lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ L ε := fun ε => by
    have e : ((Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd b ε) ▷ Δ[1] ≫
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) =
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫
          V ◁ endsUnion.ofEnd b ε := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [V])
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [V]) (by simp [V])
    simp only [c]
    rw [reassoc_of% e, ← MonoidalClosed.uncurry_natural_left, hφ, MonoidalClosed.uncurry_curry,
      lift_fst_assoc]
  let w : Fin 2 → (K ⊗ Δ[1] ⟶ X) := ![h, h']
  let lw : Fin 2 → Fin 2 → (Δ[1] ⟶ X) := ![l, l']
  have hw : ∀ s, w s ≫ p = snd _ _ ≫ g ∧ ι₀ ≫ w s = ι₀ ≫ h ∧
      (∀ ε, endIncl ε P ▷ Δ[1] ≫ w s = snd _ _ ≫ lw s ε) ∧
      (∀ ε, endIncl s (Δ[1] : SSet.{u}) ≫ L ε = lw s ε) ∧
      ∀ ε, IsCoCartesianEdge p (SSet.yonedaEquiv (lw s ε)) := fun s => by
    fin_cases s
    exacts [⟨hh, rfl, hl, fun ε => (hL ε).2.2.1, hlc⟩,
      ⟨hh', h₀, hl', fun ε => (hL ε).2.2.2, hlc'⟩]
  -- the two transports and the links agree on the ends
  have hcw : ∀ s, endIncl s U ▷ Δ[1] ≫ c = i ▷ Δ[1] ≫ w s := fun s => by
    refine endsUnion.hom_ext_whiskerRight b (fun ε => ?_) (by ext d ⟨⟨_, z⟩, _⟩; exact z.2.elim)
    rw [← comp_whiskerRight_assoc, endIncl_naturality, comp_whiskerRight_assoc, hc,
      ← comp_whiskerRight_assoc (endsUnion.ofEnd b ε), endsUnion.ofEnd_ι, (hw s).2.2.1,
      ← (hw s).2.2.2.1 ε, ← Category.assoc, ← Category.assoc (snd P Δ[1])]
    refine congrArg (· ≫ L ε) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
  obtain ⟨ψ, hψ, hψc⟩ := endsUnion.exists_desc i
    (fun s => MonoidalClosed.curry ((β_ _ _).hom ≫ w s))
    (MonoidalClosed.curry ((β_ _ _).hom ≫ c)) (fun s => by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc,
        BraidedCategory.braiding_naturality_right_assoc, hcw])
  let G : (endsUnion i : SSet.{u}) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ MonoidalClosed.uncurry ψ
  have hG : ∀ s, endsUnion.ofEnd i s ▷ Δ[1] ≫ G = w s := fun s => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hψ, MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  have hGc : endsUnion.ofCylinder i ▷ Δ[1] ≫ G = c := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hψc, MonoidalClosed.uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]
  have hbot : ∀ {Z : SSet.{u}} (f f' : (((Δ[1] : SSet.{u}) ⊗
      ((Δ[1] : SSet.{u}) ⊗ ((⊥ : P.Subcomplex) : SSet.{u})))) ⊗ Δ[1] ⟶ Z), f = f' :=
    fun f f' => by ext d ⟨⟨_, _, z⟩, _⟩; exact z.2.elim
  have hcp : c ≫ p = snd _ _ ≫ g := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨s, z⟩, t⟩ => ?_
    have hεp : ∀ ε, (((Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd b ε) ▷ Δ[1] ≫ c) ≫ p =
        snd _ _ ≫ g := fun ε => by
      rw [hc, Category.assoc, (hL ε).1, lift_snd_assoc]
    rcases endsUnion.cases b z with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨⟨_, a⟩, rfl⟩
    · exact congrArg (fun o : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ S => o.app d ((s, a), t)) (hεp 0)
    · exact congrArg (fun o : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ S => o.app d ((s, a), t)) (hεp 1)
    · exact a.2.elim
  obtain ⟨M, hMp, hMi, -, -⟩ := hp.exists_coCartesian_homotopy_of_mono (endsUnion i).ι
    (snd Δ[1] K ≫ ι₀ ≫ h) (snd _ _ ≫ g) G
    (by simp only [K, Category.assoc, hh, ι₀_snd_assoc, const_comp, comp_const])
    (endsUnion.hom_ext_whiskerRight _ (fun s => by
        rw [← Category.assoc, hG, (hw s).1, whiskerRight_snd_assoc, whiskerRight_snd_assoc])
      (by rw [← Category.assoc, hGc, hcp, whiskerRight_snd_assoc, whiskerRight_snd_assoc]))
    (endsUnion.hom_ext _ (fun s => by
        rw [← ι₀_comp_assoc, hG, (hw s).2.1, ← Category.assoc (endsUnion.ofEnd i s), endsUnion.ofEnd_ι, lift_snd_assoc,
          Category.id_comp])
      (by
        rw [← ι₀_comp_assoc, hGc, ← Category.assoc (endsUnion.ofCylinder i),
          endsUnion.ofCylinder_ι, whiskerLeft_snd_assoc]
        refine endsUnion.hom_ext_whiskerLeft b (fun ε => ?_)
          (by ext d ⟨_, _, z⟩; exact z.2.elim)
        rw [← ι₀_comp_assoc, hc, whiskerLeft_snd_assoc, ← Category.assoc (endsUnion.ofEnd b ε),
          endsUnion.ofEnd_ι, ← ι₀_comp_assoc, hl, ι₀_snd_assoc, const_comp, comp_const,
          ← Category.assoc, show ι₀ ≫ lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst _ _)
            (snd _ _) = fst _ _ ≫ ι₀ from CartesianMonoidalCategory.hom_ext _ _ (by simp)
              (by simp [comp_const]), Category.assoc, (hL ε).2.1]
        simp only [comp_const]))
    (fun k => by
      have hpt : ∀ {A A' : SSet.{u}} (f : A ⟶ A') (x : A _⦋0⦌) (o : A' ⊗ Δ[1] ⟶ X),
          lift (SSet.const (f.app _ x)) (𝟙 Δ[1]) ≫ o =
            lift (SSet.const x) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ o := fun f x o => by
        rw [lift_whiskerRight_assoc, const_comp]
      obtain ⟨s, ⟨r, a⟩, rfl⟩ | ⟨⟨s, z⟩, rfl⟩ := endsUnion.vertex_cases (k := k)
      · obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective r
        refine cast (congrArg (fun o => IsCoCartesianEdge p (SSet.yonedaEquiv o))
          (hpt (endsUnion.ofEnd i s) _ G).symm) ?_
        rw [hG]
        have e := hpt (endIncl r P) a (w s)
        rw [(hw s).2.2.1, lift_snd_assoc, Category.id_comp] at e
        exact cast (congrArg (fun o => IsCoCartesianEdge p (SSet.yonedaEquiv o)) e.symm)
          ((hw s).2.2.2.2 r)
      · obtain ⟨ε, a, rfl⟩ | ⟨⟨_, a⟩, -⟩ := endsUnion.vertex_cases (k := z)
        · obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
          refine cast (congrArg (fun o => IsCoCartesianEdge p (SSet.yonedaEquiv o))
            (hpt (endsUnion.ofCylinder i) _ G).symm) ?_
          rw [hGc]
          have e := hpt ((Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd b ε) ((endIncl s P).app _ a) c
          rw [hc] at e
          have e' : lift (SSet.const ((endIncl s P).app _ a)) (𝟙 Δ[1]) ≫
              lift (fst _ _ ≫ fst _ _) (snd _ _) = endIncl s (Δ[1] : SSet.{u}) :=
            CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp)
          replace e := e.trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ L ε) e').trans ((hw s).2.2.2.1 ε)))
          exact cast (congrArg (fun o => IsCoCartesianEdge p (SSet.yonedaEquiv o)) e.symm)
            ((hw s).2.2.2.2 ε)
        · exact a.2.elim)
  refine ⟨ι₁ ≫ M, ?_, ?_, ?_, fun ε => ?_⟩
  · rw [Category.assoc, hMp, ι₁_snd_assoc, const_comp]
  · rw [← ι₁_comp_assoc, ← endsUnion.ofEnd_ι i 0, comp_whiskerRight_assoc, hMi, hG]
    rfl
  · rw [← ι₁_comp_assoc, ← endsUnion.ofEnd_ι i 1, comp_whiskerRight_assoc, hMi, hG]
    rfl
  · rw [← ι₁_comp_assoc, show (Δ[1] : SSet.{u}) ◁ endIncl ε P =
      ((Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd b ε) ≫
        endsUnion.ofCylinder i ≫ (endsUnion i).ι by
        rw [endsUnion.ofCylinder_ι, ← MonoidalCategory.whiskerLeft_comp, endsUnion.ofEnd_ι]]
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hMi, hGc, hc, ← Category.assoc,
      ← Category.assoc (fst _ _)]
    refine congrArg (· ≫ L ε) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])

end InfinityCat
