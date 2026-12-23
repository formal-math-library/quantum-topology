import Canon.Lemmas.InfinityCat.BarContraction.Composite
import Canon.Lemmas.InfinityCat.BarContraction.Transport
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# An extra degeneracy contracts a coCartesian fibration

Let `F` be an endofunctor of `C` with transformations `ε : F ⟶ 𝟭`, `δ : F ⟶ F ⋙ F` and
`ω : F ⟶ z` to a constant functor and a morphism `e : z ⟶ F z`, with `δ ≫ F ε = 𝟙`,
`δ ≫ F ω = ω ≫ e` and `e ≫ ω z = 𝟙`.  For a coCartesian fibration `p : X ⟶ N(C)` let `μ` be
transport along `ω`, from the base change of `p` along `F` to the fibre over `z`, and `σ` transport
along `e`.  Then `σ ≫ μ` is equivalent to the identity, and transport along `δ` is joined by
transformations with coCartesian components to the identity and to `μ ≫ σ`, so that these become
equivalent after any map that inverts coCartesian edges.

This is the argument that an augmented simplicial object with an extra degeneracy is a colimit
diagram (Lurie, *Higher topos theory*, Lemma 6.1.3.16), in the fibrewise form.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_transports`: the two transports exist.
* `InfinityCat.IsCoCartesianFibration.isInvertibleEdge_transport`: `μ` inverts coCartesian edges.
* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_section_transport`: `σ ≫ μ`.
* `InfinityCat.IsCoCartesianFibration.exists_contraction_homotopies`: `μ ≫ σ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : Type u} [Category.{0} C] {F : C ⥤ C} {X : SSet.{u}} {p : X ⟶ nerve C} {z : C}
  {ω : F ⟶ (Functor.const C).obj z} {e : z ⟶ F.obj z}
  {μ : pullback p (nerveMap F) ⟶ fibre p (nerveEquiv.symm z)}
  {h : pullback p (nerveMap F) ⊗ Δ[1] ⟶ X}
  {σ : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⟶ pullback p (nerveMap F)}
  {s : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⊗ Δ[1] ⟶ X}

private theorem comp_const_nerve {K L : SSet.{u}} (g : K ⟶ L) (x : ComposableArrows C 0) :
    g ≫ (SSet.const x : L ⟶ nerve C) = SSet.const x :=
  comp_const (Z := nerve C) g x

private theorem nerveMap_const_nerve {J : Type u} [Category.{0} J] (c : C) :
    nerveMap ((Functor.const J).obj c) = SSet.const (nerveEquiv.symm c) :=
  nerveMap_const c

private theorem const_comp_nerveMap {K : SSet.{u}} (F : C ⥤ C) (c : C) :
    (SSet.const (nerveEquiv.symm c) : K ⟶ nerve C) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj c)) :=
  (const_comp (nerveEquiv.symm c : (nerve C) _⦋0⦌) (nerveMap F)).trans
    (congrArg SSet.const ((ComposableArrows.ext₀ rfl :
      (nerveEquiv.symm c : ComposableArrows C 0) ⋙ F = nerveEquiv.symm (F.obj c))))

private theorem fibre_ι_comp_nerve (x : ComposableArrows C 0) :
    (fibre p x).ι ≫ p = SSet.const x :=
  fibre_ι_comp p x

/-- Transport along `ω` and along `e`. -/
theorem IsCoCartesianFibration.exists_transports (hp : IsCoCartesianFibration p)
    (ω : F ⟶ (Functor.const C).obj z) (e : z ⟶ F.obj z) :
    ∃ (μ : pullback p (nerveMap F) ⟶ fibre p (nerveEquiv.symm z))
      (h : pullback p (nerveMap F) ⊗ Δ[1] ⟶ X)
      (σ : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⟶ pullback p (nerveMap F))
      (s : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⊗ Δ[1] ⟶ X),
      (h ≫ p = pullback.snd p (nerveMap F) ▷ Δ[1] ≫ nerveHomotopy ω ∧
        (∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))) ∧
        ι₀ ≫ h = pullback.fst p (nerveMap F) ∧
        ι₁ ≫ h = μ ≫ (fibre p (nerveEquiv.symm z)).ι) ∧
      (s ≫ p = SSet.const (nerveEquiv.symm z) ▷ Δ[1] ≫ nerveHomotopy ((Functor.const C).map e) ∧
        (∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s))) ∧
        ι₀ ≫ s = (fibre p (nerveEquiv.symm z)).ι ∧
        σ ≫ pullback.fst p (nerveMap F) = ι₁ ≫ s ∧
        σ ≫ pullback.snd p (nerveMap F) = SSet.const (nerveEquiv.symm z)) := by
  obtain ⟨h, hh₁, hh₀, hhc⟩ := hp.exists_coCartesian_homotopy (pullback.fst p (nerveMap F))
    (pullback.snd p (nerveMap F) ▷ Δ[1] ≫ nerveHomotopy ω)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, pullback.condition])
  have hend : (ι₁ ≫ h) ≫ p = SSet.const (nerveEquiv.symm z) := by
    rw [Category.assoc, hh₁, ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_const_nerve,
      comp_const_nerve]
  let Z : SSet.{u} := (fibre p (nerveEquiv.symm z) : SSet.{u})
  obtain ⟨s, hs₁, hs₀, hsc⟩ := hp.exists_coCartesian_homotopy (fibre p (nerveEquiv.symm z)).ι
    ((SSet.const (nerveEquiv.symm z) : Z ⟶ nerve C) ▷ Δ[1] ≫
      nerveHomotopy ((Functor.const C).map e))
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, nerveMap_const_nerve, comp_const_nerve,
      fibre_ι_comp_nerve])
  have hsend : (ι₁ ≫ s) ≫ p =
      (SSet.const (nerveEquiv.symm z) : Z ⟶ nerve C) ≫ nerveMap F := by
    rw [Category.assoc, hs₁, ι₁_comp_assoc, ι₁_nerveHomotopy, nerveMap_const_nerve,
      comp_const_nerve, const_comp_nerveMap]
  exact ⟨Subcomplex.lift (ι₁ ≫ h) (range_le_fibre p _ _ hend), h,
    pullback.lift (ι₁ ≫ s) (SSet.const (nerveEquiv.symm z)) hsend, s,
    ⟨hh₁, hhc, hh₀, (Subcomplex.lift_ι _ _).symm⟩,
    ⟨hs₁, hsc, hs₀, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩⟩

/-- Transport along `ω` carries coCartesian edges to invertible edges. -/
theorem IsCoCartesianFibration.isInvertibleEdge_transport (hp : IsCoCartesianFibration p)
    (hhc : ∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (hh₀ : ι₀ ≫ h = pullback.fst p (nerveMap F))
    (hh₁ : ι₁ ≫ h = μ ≫ (fibre p (nerveEquiv.symm z)).ι) {a : (pullback p (nerveMap F)) _⦋1⦌}
    (ha : IsCoCartesianEdge (pullback.snd p (nerveMap F)) a) :
    (fibre p (nerveEquiv.symm z) : SSet.{u}).IsInvertibleEdge (μ.app _ a) := by
  have := hp.1
  have key : IsCoCartesianEdge p ((ι₁ ≫ h).app _ a) := by
    refine isCoCartesianEdge_app_end hp.1 h a ?_ hhc
    rw [hh₀]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p (nerveMap F)) a).2 ha
  rw [hh₁] at key
  let m : Edge ((fibre p (nerveEquiv.symm z) : SSet.{u}).δ 1 (μ.app _ a))
      ((fibre p (nerveEquiv.symm z) : SSet.{u}).δ 0 (μ.app _ a)) := Edge.mk' (μ.app _ a)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (p := p) m key
  exact ⟨I⟩

/-- **Transport along `ω` after transport along `e`** is equivalent to the identity. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_section_transport
    (hp : IsCoCartesianFibration p) (he : e ≫ ω.app z = 𝟙 z)
    (hhp : h ≫ p = pullback.snd p (nerveMap F) ▷ Δ[1] ≫ nerveHomotopy ω)
    (hhc : ∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (hh₀ : ι₀ ≫ h = pullback.fst p (nerveMap F))
    (hh₁ : ι₁ ≫ h = μ ≫ (fibre p (nerveEquiv.symm z)).ι)
    (hsp : s ≫ p = SSet.const (nerveEquiv.symm z) ▷ Δ[1] ≫ nerveHomotopy ((Functor.const C).map e))
    (hsc : ∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)))
    (hs₀ : ι₀ ≫ s = (fibre p (nerveEquiv.symm z)).ι)
    (hσ : σ ≫ pullback.fst p (nerveMap F) = ι₁ ≫ s)
    (hσb : σ ≫ pullback.snd p (nerveMap F) = SSet.const (nerveEquiv.symm z)) :
    AreNaturallyEquivalent (σ ≫ μ) (𝟙 _) := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm z) : SSet.{u}) :=
    quasicategory_fibre p (nerveEquiv.symm z : ComposableArrows C 0)
  let K : SSet.{u} := (fibre p (nerveEquiv.symm z) : SSet.{u})
  let c : K ⟶ nerve C := SSet.const (nerveEquiv.symm z)
  obtain ⟨m, m₀, m₁, mp, mi⟩ := hp.exists_invertible_transport_trans
    ((Functor.const C).map e) ((Functor.const C).map (ω.app z)) (𝟙 ((Functor.const C).obj z))
    (by rw [← Functor.map_comp, he, CategoryTheory.Functor.map_id]) c
    (a := s) (h := fst _ _ ≫ (fibre p (nerveEquiv.symm z)).ι) (h' := σ ▷ Δ[1] ≫ h) hsp hsc
    (by
      rw [nerveHomotopy_id, whiskerRight_fst_assoc, nerveMap_const_nerve, comp_const_nerve,
        Category.assoc, fibre_ι_comp_nerve])
    (fun v => by
      refine cast (congrArg (IsCoCartesianEdge p) ?_)
        (isCoCartesianEdge_σ (p := p) hp.1 v.1)
      rw [component_fst_comp]
      rfl)
    (by
      rw [Category.assoc, hhp, ← comp_whiskerRight_assoc, hσb]
      exact (const_whiskerRight_nerveHomotopy ω z K).trans
        (const_whiskerRight_nerveHomotopy ((Functor.const C).map (ω.app z)) z K).symm)
    (fun v => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _)
    (by rw [ι₀_fst_assoc, hs₀])
    (by rw [ι₀_comp_assoc, hh₀, hσ])
  refine (areNaturallyEquivalent_fibre m ?_ ?_ ?_ mi).symm
  · rw [m₀, ι₁_fst_assoc, Category.id_comp]
  · rw [m₁, ι₁_comp_assoc, hh₁, Category.assoc]
  · rw [mp, nerveMap_const_nerve, comp_const_nerve, comp_const_nerve]
    rfl

/-- **An extra degeneracy contracts.**  An endomorphism of the base change has transformations
with coCartesian components over `ε` to the identity and over `ω` to transport along `ω` and
along `e`. -/
theorem IsCoCartesianFibration.exists_contraction_homotopies
    (hp : IsCoCartesianFibration p) (ε : F ⟶ 𝟭 C) (δ : F ⟶ F ⋙ F)
    (hδ : ∀ c, δ.app c ≫ F.map (ε.app c) = 𝟙 (F.obj c))
    (hω : ∀ c, δ.app c ≫ F.map (ω.app c) = ω.app c ≫ e)
    (hhp : h ≫ p = pullback.snd p (nerveMap F) ▷ Δ[1] ≫ nerveHomotopy ω)
    (hhc : ∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (hh₀ : ι₀ ≫ h = pullback.fst p (nerveMap F))
    (hh₁ : ι₁ ≫ h = μ ≫ (fibre p (nerveEquiv.symm z)).ι)
    (hsp : s ≫ p = SSet.const (nerveEquiv.symm z) ▷ Δ[1] ≫ nerveHomotopy ((Functor.const C).map e))
    (hsc : ∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)))
    (hs₀ : ι₀ ≫ s = (fibre p (nerveEquiv.symm z)).ι)
    (hσ : σ ≫ pullback.fst p (nerveMap F) = ι₁ ≫ s)
    (hσb : σ ≫ pullback.snd p (nerveMap F) = SSet.const (nerveEquiv.symm z)) :
    ∃ (h₁ h₂ : pullback p (nerveMap F) ⊗ Δ[1] ⟶ pullback p (nerveMap F)),
      ι₀ ≫ h₁ = ι₀ ≫ h₂ ∧ ι₁ ≫ h₁ = 𝟙 _ ∧ ι₁ ≫ h₂ = μ ≫ σ ∧
      h₁ ≫ pullback.snd _ _ = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy ε ∧
      h₂ ≫ pullback.snd _ _ = pullback.snd _ _ ▷ Δ[1] ≫ nerveHomotopy ω ∧
      (∀ v, IsCoCartesianEdge (pullback.snd p (nerveMap F))
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁))) ∧
      ∀ v, IsCoCartesianEdge (pullback.snd p (nerveMap F))
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)) := by
  have := hp.1
  let P := pullback p (nerveMap F)
  let c : P ⟶ nerve C := pullback.snd p (nerveMap F)
  let π : P ⟶ X := pullback.fst p (nerveMap F)
  -- the transformations used
  let Fε : F ⋙ F ⟶ F :=
    { app := fun x => F.map (ε.app x)
      naturality := fun x y φ => by
        simp only [Functor.comp_map, ← Functor.map_comp, ε.naturality]
        rfl }
  let Fω : F ⋙ F ⟶ (Functor.const C).obj (F.obj z) :=
    { app := fun x => F.map (ω.app x)
      naturality := fun x y φ => by
        simp only [Functor.comp_map, ← Functor.map_comp, ω.naturality]
        simp }
  -- transports of the tautological diagram
  obtain ⟨a, ap, a₀, ac⟩ := hp.exists_coCartesian_homotopy π (c ▷ Δ[1] ≫ nerveHomotopy δ)
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, pullback.condition])
  have a₁ : (ι₁ ≫ a) ≫ p = c ≫ nerveMap (F ⋙ F) := by
    rw [Category.assoc, ap, ι₁_comp_assoc, ι₁_nerveHomotopy]
  obtain ⟨b, bp, b₀, bc⟩ := hp.exists_coCartesian_homotopy (ι₁ ≫ a)
    (c ▷ Δ[1] ≫ nerveHomotopy Fε) (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, a₁])
  obtain ⟨d, dp, d₀, dc⟩ := hp.exists_coCartesian_homotopy (ι₁ ≫ a)
    (c ▷ Δ[1] ≫ nerveHomotopy Fω) (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, a₁])
  obtain ⟨k, kp, k₀, kc⟩ := hp.exists_coCartesian_homotopy π
    (c ▷ Δ[1] ≫ nerveHomotopy (ω ≫ (Functor.const C).map e))
    (by rw [ι₀_comp_assoc, ι₀_nerveHomotopy, pullback.condition])
  obtain ⟨m, m₀, m₁, mp, mi⟩ := hp.exists_invertible_transport_trans δ Fε (𝟙 F)
    (NatTrans.ext (funext fun x => hδ x)) c (h := fst _ _ ≫ π) ap ac
    (by rw [nerveHomotopy_id, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
    (fun v => by
      refine cast (congrArg (IsCoCartesianEdge p) ?_)
        (isCoCartesianEdge_σ (p := p) hp.1 (π.app _ v))
      rw [component_fst_comp])
    bp bc (by rw [ι₀_fst_assoc, a₀]) b₀
  obtain ⟨n, n₀, n₁, np, ni⟩ := hp.exists_invertible_transport_trans δ Fω
    (ω ≫ (Functor.const C).map e) (NatTrans.ext (funext fun x => hω x)) c ap ac kp kc dp dc
    (by rw [k₀, a₀]) d₀
  obtain ⟨o, o₀, o₁, op', oi⟩ := hp.exists_invertible_transport_trans ω
    ((Functor.const C).map e) (ω ≫ (Functor.const C).map e) rfl c (h' := μ ▷ Δ[1] ≫ s)
    hhp hhc kp kc
    (by
      rw [Category.assoc, hsp, ← comp_whiskerRight_assoc, comp_const_nerve, nerveHomotopy_const_map]
      simp only [whiskerRight_snd_assoc]
      rfl)
    (fun v => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hsc _)
    (by rw [k₀, hh₀]) (by rw [ι₀_comp_assoc, hs₀, hh₁])
  have hFF : nerveMap (F ⋙ F) = nerveMap F ≫ nerveMap F := rfl
  have hcF : (SSet.const (nerveEquiv.symm z) : P ⟶ nerve C) ≫ nerveMap F =
      c ≫ nerveMap ((Functor.const C).obj (F.obj z)) := by
    rw [const_comp_nerveMap, nerveMap_const_nerve, comp_const_nerve]
  have hεF : nerveHomotopy ε ≫ nerveMap F = nerveHomotopy Fε :=
    (nerveHomotopy_whiskerRight ε F).trans (nerveHomotopy_congr rfl rfl fun _ => HEq.rfl)
  have hωF : nerveHomotopy ω ≫ nerveMap F = nerveHomotopy Fω :=
    (nerveHomotopy_whiskerRight ω F).trans (nerveHomotopy_congr rfl
      (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (F.map_id _))
      fun _ => HEq.rfl)
  have hinv : ∀ {t : P ⊗ Δ[1] ⟶ X} (_ : IsInvertibleTransformation t) (v : P _⦋0⦌),
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ t)) :=
    fun ht v => isCoCartesianEdge_component_of_isInvertibleTransformation hp ht v
  have hreverse : ∀ {T : P ⊗ Δ[1] ⟶ X} {G : P ⟶ nerve C}, T ≫ p = fst _ _ ≫ G →
      IsInvertibleTransformation T → ∃ R : P ⊗ Δ[1] ⟶ X, ι₀ ≫ R = ι₁ ≫ T ∧ ι₁ ≫ R = ι₀ ≫ T ∧
        R ≫ p = fst _ _ ≫ G ∧ IsInvertibleTransformation R := fun {T G} hT hTi => by
    obtain ⟨R, R₀, R₁, Rp, Ri⟩ := hp.exists_invertible_between_ends T (fst _ _ ≫ ι₀ ≫ T)
      (by rw [Category.assoc, Category.assoc, hT, ι₀_fst_assoc])
      (by rw [ι₀_fst_assoc]) (hinv hTi) (fun v => by
        refine cast (congrArg (IsCoCartesianEdge p) ?_)
          (isCoCartesianEdge_σ (p := p) hp.1 ((ι₀ ≫ T).app _ v))
        rw [component_fst_comp])
    exact ⟨R, R₀, by rw [R₁, ι₁_fst_assoc], by rw [Rp, hT, ι₁_fst_assoc], Ri⟩
  -- compose with the inverses
  obtain ⟨m', m'₀, m'₁, m'p, m'i⟩ := hreverse mp mi
  obtain ⟨b', b'₀, b'₁, b'p, b'c⟩ := exists_coCartesian_composite hp.1 b m'
    (by rw [m'₀, m₁]) (by rw [m'p, bp, ι₁_comp_assoc, ι₁_nerveHomotopy]) bc (hinv m'i)
  obtain ⟨n', n'₀, n'₁, n'p, n'i⟩ := hreverse np ni
  obtain ⟨d', d'₀, d'₁, d'p, d'c⟩ := exists_coCartesian_composite hp.1 d n'
    (by rw [n'₀, n₁]) (by rw [n'p, dp, ι₁_comp_assoc, ι₁_nerveHomotopy]) dc (hinv n'i)
  obtain ⟨f, f₀, f₁, fp, fc⟩ := exists_coCartesian_composite hp.1 d' o
    (by rw [d'₁, n'₁, o₀, n₀]) (by rw [op', d'p, dp, ι₁_comp_assoc, ι₁_nerveHomotopy]) d'c
    (hinv oi)
  have hlift : ∀ {t : P ⊗ Δ[1] ⟶ X} {β : P ⊗ Δ[1] ⟶ nerve C} (ht : t ≫ p = β ≫ nerveMap F),
      (∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ t))) →
      ∀ v : P _⦋0⦌, IsCoCartesianEdge (pullback.snd p (nerveMap F))
        (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ pullback.lift t β ht)) :=
    fun ht htc v => by
      rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
        (IsPullback.of_hasPullback p (nerveMap F)), ← SSet.yonedaEquiv_comp, Category.assoc,
        pullback.lift_fst]
      exact htc v
  have hb' : b' ≫ p = (c ▷ Δ[1] ≫ nerveHomotopy ε) ≫ nerveMap F := by
    rw [b'p, bp, Category.assoc, hεF]
  have hf' : f ≫ p = (c ▷ Δ[1] ≫ nerveHomotopy ω) ≫ nerveMap F := by
    rw [fp, d'p, dp, Category.assoc, hωF]
  refine ⟨pullback.lift b' _ hb', pullback.lift f _ hf', ?_, ?_, ?_, pullback.lift_snd _ _ _,
    pullback.lift_snd _ _ _, hlift hb' b'c, hlift hf' fc⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, b'₀, b₀, f₀, d'₀,
        d₀]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ι₀_comp_assoc,
        ι₀_nerveHomotopy, ι₀_comp_assoc, ι₀_nerveHomotopy]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, b'₁, m'₁, m₀, ι₁_fst_assoc, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, ι₁_nerveHomotopy, Category.id_comp]
      exact Category.comp_id c
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, f₁, o₁, ι₁_comp_assoc, Category.assoc, hσ]
    · rw [Category.assoc, pullback.lift_snd, ι₁_comp_assoc, ι₁_nerveHomotopy,
        nerveMap_const_nerve, comp_const_nerve, Category.assoc, hσb, comp_const_nerve]

end InfinityCat
