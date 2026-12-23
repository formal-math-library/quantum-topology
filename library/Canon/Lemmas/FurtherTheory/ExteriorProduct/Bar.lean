import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.ExteriorProduct.FibreMaps
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Pairs
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Squares on the objects of a two-sided bar construction

Let `hB : B ⟶ E` and `hC : C ⟶ E` be monoidal functors to a monoidal infinity-category that agree
on `A`.  An object of the bar construction `B ×_A C` has as images in `E` two edges with one end.
Squares with these edges as sides, together with a coCartesian edge out of their top family over a
given family `ω` of edges of `N(Δᵒᵖ)`, exist and are unique up to a contractible choice.

## Main results

* `FurtherTheory.ExteriorProduct.exists_toSides`: the squares are trivially fibred over the pairs
  of sides with one end.
* `FurtherTheory.ExteriorProduct.areNaturallyEquivalent_iff_exists`
* `FurtherTheory.ExteriorProduct.exists_value`
* `FurtherTheory.ExteriorProduct.exists_sides`
* `FurtherTheory.ExteriorProduct.trivialFibrations_bar`
* `FurtherTheory.ExteriorProduct.areNaturallyEquivalent_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.ExteriorProduct

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- **Squares are trivially fibred over the pairs of their sides**, the pairs of objects of the
right and of the left action of `E` on itself over one family. -/
theorem exists_toSides (hq : IsDeltaMonoidal 1 q) :
    ∃ t : (rightSelfTensored (selfTensored.toBase q) : SSet.{u}) ⟶
        pullback (rightSelfTensored.toOperad q) (selfTensored.toOperad q),
      t ≫ pullback.fst _ _ ≫ (rightSelfTensored q).ι = (rightSelfTensored _).ι ≫
          (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q) ∧
        t ≫ pullback.snd _ _ = rightSelfTensored.toOperad (selfTensored.toBase q) ∧
          trivialFibrations t := by
  have hr : Subcomplex.range ((rightSelfTensored (selfTensored.toBase q)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q)) ≤ rightSelfTensored q := by
    refine rightSelfTensored.range_le _ ?_ fun y => ?_
    · simp only [Category.assoc, ← Functor.map_comp, reassoc_of% map_arrowEnd]
      exact rightSelfTensored.ι_map
    · rw [NatTrans.comp_app_apply, ihomEdge_map_app]
      exact selfTensored.isCoCartesianEdge_toOperad_of_toBase hq.isCoCartesianFibration
        (rightSelfTensored.isCoCartesianEdge_vertex y)
  have h₀ : Subcomplex.lift _ hr ≫ rightSelfTensored.toOperad q =
      rightSelfTensored.toOperad (selfTensored.toBase q) ≫ selfTensored.toOperad q := by
    rw [rightSelfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      map_arrowEnd]
    exact (Category.assoc _ _ _).symm
  let t := pullback.lift _ _ h₀
  have h₁ : t ≫ pullback.fst _ _ ≫ (rightSelfTensored q).ι = (rightSelfTensored _).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q) := by
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
  have h₂ : t ≫ pullback.snd _ _ = rightSelfTensored.toOperad (selfTensored.toBase q) :=
    pullback.lift_snd _ _ _
  refine ⟨t, h₁, h₂, fun A K i hi => ⟨fun {σ b} sq => ?_⟩⟩
  have : Mono i := hi
  obtain ⟨σ', hσ, hf, hs⟩ := exists_square_extension hq i σ (b ≫ pullback.fst _ _)
    (b ≫ pullback.snd _ _) (by rw [Category.assoc, pullback.condition, Category.assoc])
    (by rw [← h₁, reassoc_of% sq.w, Category.assoc]) (by rw [← h₂, reassoc_of% sq.w])
  refine ⟨⟨⟨σ', hσ, pullback.hom_ext ?_ (by rw [Category.assoc, h₂, hs])⟩⟩⟩
  rw [← cancel_mono (rightSelfTensored q).ι, Category.assoc, Category.assoc, h₁, hf]

/-- A trivial fibration stays one on pulling back along a map, also when both are followed by a
monomorphism. -/
theorem trivialFibrations_fst_of_comp {Z S P M : SSet.{u}} {β : Z ⟶ P} {T : S ⟶ P} {m : P ⟶ M}
    (hm : ∀ {K : SSet.{u}} {a b : K ⟶ P}, a ≫ m = b ≫ m → a = b) {b' : Z ⟶ M} {T' : S ⟶ M}
    (hb : β ≫ m = b') (hT' : T ≫ m = T') (hT : trivialFibrations T) :
    trivialFibrations (pullback.fst b' T') := by
  subst hb hT'
  intro A K i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := hT i hi
  have sq' : CommSq (a ≫ pullback.snd _ _) i T (b ≫ β) := ⟨hm (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% sq.w, Category.assoc,
      Category.assoc])⟩
  refine ⟨⟨⟨pullback.lift b sq'.lift (by rw [reassoc_of% sq'.fac_right]), ?_,
    pullback.lift_fst _ _ _⟩⟩⟩
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, sq.w]
  · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]

/-- **Values on a contractible choice**: a map on objects together with a choice, unique up to a
contractible choice, comes from the map `a` on the objects if one choice for all objects gives
`a`. -/
theorem areNaturallyEquivalent_iff_exists [Quasicategory E] {Z S X : SSet.{u}} {s : Z ⟶ X}
    {s' : S ⟶ X} (ht : trivialFibrations (pullback.fst s s')) {v : S ⟶ E} {a : Z ⟶ E} :
    AreNaturallyEquivalent (pullback.fst s s' ≫ a) (pullback.snd s s' ≫ v) ↔
      ∃ x : Z ⟶ S, x ≫ s' = s ∧ AreNaturallyEquivalent (x ≫ v) a := by
  refine ⟨fun h => ⟨trivialFibrationSection ht ≫ pullback.snd _ _, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← pullback.condition, trivialFibrationSection_comp_assoc]
  · simpa only [Category.assoc, trivialFibrationSection_comp_assoc] using
      (h.comp_left (trivialFibrationSection ht)).symm
  · rintro ⟨x, hx, h⟩
    have h' := (areNaturallyEquivalent_of_comp_eq ht
      (f := pullback.fst _ _ ≫ pullback.lift (𝟙 _) x (by rw [Category.id_comp, hx])) (g := 𝟙 _)
      (by rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp])).comp_right
        (pullback.snd _ _ ≫ v)
    simp only [Category.assoc, pullback.lift_snd_assoc, Category.id_comp] at h'
    exact (h.symm.comp_left _).trans h'

/-- The value on a contractible choice is a map, unique up to natural equivalence. -/
theorem exists_value (hq : IsCoCartesianFibration q) {Z S X : SSet.{u}} {s : Z ⟶ X} {s' : S ⟶ X}
    (ht : trivialFibrations (pullback.fst s s')) {v : S ⟶ E}
    (hv : v ≫ q = SSet.const (NDelta.corolla 1)) :
    ∃ P : Z ⟶ (deltaUnderlying 1 q : SSet.{u}), ∀ P' : Z ⟶ (deltaUnderlying 1 q : SSet.{u}),
      AreNaturallyEquivalent (pullback.fst s s' ≫ P' ≫ (deltaUnderlying 1 q).ι)
        (pullback.snd s s' ≫ v) ↔ AreNaturallyEquivalent P P' := by
  have := hq.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration q
  have hP : (trivialFibrationSection ht ≫ pullback.snd s s' ≫ v) ≫ q =
      SSet.const (NDelta.corolla 1) := by
    simp only [Category.assoc, hv, comp_const]
  refine ⟨Subcomplex.lift _ (range_le_fibre q _ _ hP), fun P' => ⟨fun h => ?_,
    fun h => (areNaturallyEquivalent_iff_exists ht).2
      ⟨trivialFibrationSection ht ≫ pullback.snd _ _, ?_, ?_⟩⟩⟩
  · refine areNaturallyEquivalent_of_comp_ι ?_
    simpa only [Subcomplex.lift_ι, trivialFibrationSection_comp_assoc] using
      h.symm.comp_left (trivialFibrationSection ht)
  · rw [Category.assoc, ← pullback.condition, trivialFibrationSection_comp_assoc]
  · simpa only [Subcomplex.lift_ι, Category.assoc] using h.comp_right (deltaUnderlying 1 q).ι

section Values

variable {ω : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1)}

/-- A square has a coCartesian edge out of its top family over a given edge, unique up to a
contractible choice. -/
theorem trivialFibrations_top (hq : IsCoCartesianFibration q)
    (hω : ω ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u}) :
    trivialFibrations (pullback.snd ((coCartesianArrows q).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q))
      (CartesianMonoidalCategory.lift
        (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
        (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω))) := by
  intro A K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  have hc := pullback.condition (f := (coCartesianArrows q).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q))
    (g := CartesianMonoidalCategory.lift
      (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
      (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω))
  have h₁ := congrArg (fun g => a ≫ g ≫ fst _ _) hc
  have h₂ := congrArg (fun g => a ≫ g ≫ snd _ _) hc
  simp only [Category.assoc, lift_fst, lift_snd, reassoc_of% sq.w] at h₁ h₂
  obtain ⟨k, hk, hkp, hk₀, hkc⟩ := hq.exists_edges i
    (b ≫ rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω)
    (b ≫ rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
    (a ≫ pullback.fst _ _ ≫ (coCartesianArrows q).ι)
    (by
      simp only [Category.assoc, selfTensored.source_comp, hω]
      rw [← Category.assoc (rightSelfTensored.source _), rightSelfTensored.source_comp,
        Category.assoc])
    (by simpa only [Category.assoc] using h₂) (by simpa only [Category.assoc] using h₁)
    (fun x => (vertex_mem_fullSubcomplex_iff _).1 ((a ≫ pullback.fst _ _).app _ x).2)
  have hle : Subcomplex.range k ≤ coCartesianArrows q := range_le_fullSubcomplex k hkc
  refine ⟨⟨⟨pullback.lift (Subcomplex.lift k hle) b ?_, ?_, pullback.lift_snd _ _ _⟩⟩⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, comp_lift, comp_lift, hkp, hk₀]
  · refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (coCartesianArrows q).ι, Category.assoc, Category.assoc,
        pullback.lift_fst_assoc, Subcomplex.lift_ι, hk, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, sq.w]

variable {A B C : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- The images in `E` of the two edges that give an object of the bar construction are edges of
the actions of `E` on itself, with one end. -/
theorem exists_sides (hhB : IsMonoidalFunctor qB q hB) (hhC : IsMonoidalFunctor qC q hC)
    (hfg : f ≫ hB = g ≫ hC) :
    ∃ β : pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ⟶
        pullback (rightSelfTensored.toOperad q) (selfTensored.toOperad q),
      β ≫ pullback.fst _ _ ≫ (rightSelfTensored q).ι = pullback.fst _ _ ≫
          rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB ∧
        β ≫ pullback.snd _ _ ≫ (selfTensored q).ι = pullback.snd _ _ ≫
          leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC := by
  let k₁ := pullback.fst (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)
    ≫ rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB
  let k₂ := pullback.snd (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)
    ≫ leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC
  have he₁ : k₁ ≫ arrowEnd E 1 = pullback.fst _ _ ≫ pullback.fst _ _ ≫ f ≫ hB := by
    simp only [k₁, rightModuleOfFunctor.arrow, Category.assoc, map_arrowEnd]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (pullback.condition_assoc (g := rightSelfTensored.toOperad qB) hB).symm
  have he₂ : k₂ ≫ arrowEnd E 1 = pullback.snd _ _ ≫ pullback.fst _ _ ≫ g ≫ hC := by
    simp only [k₂, leftModuleOfFunctor.arrow, Category.assoc, map_arrowEnd]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (pullback.condition_assoc (g := selfTensored.toOperad qC) hC).symm
  have hr₁ : Subcomplex.range k₁ ≤ rightSelfTensored q := by
    refine rightSelfTensored.range_le k₁ ?_ fun y => ?_
    · rw [← Category.assoc k₁ (arrowEnd E 1), he₁]
      simp only [k₁, rightModuleOfFunctor.arrow, Category.assoc, ← Functor.map_comp, hhB.1,
        rightSelfTensored.ι_map]
      exact congrArg (pullback.fst _ _ ≫ ·)
        (pullback.condition_assoc (g := rightSelfTensored.toOperad qB)
          (qB ≫ NDelta.markedFirstArrow)).symm
    · simp only [k₁, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hhB.2 _ (rightSelfTensored.isCoCartesianEdge_vertex _)
  have hr₂ : Subcomplex.range k₂ ≤ selfTensored q := by
    refine selfTensored.range_le k₂ ?_ fun y => ?_
    · rw [← Category.assoc k₂ (arrowEnd E 1), he₂]
      simp only [k₂, leftModuleOfFunctor.arrow, Category.assoc, ← Functor.map_comp, hhC.1,
        selfTensored.ι_map]
      exact congrArg (pullback.snd _ _ ≫ ·)
        (pullback.condition_assoc (g := selfTensored.toOperad qC)
          (qC ≫ NDelta.markedArrow)).symm
    · simp only [k₂, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hhC.2 _ (selfTensored.isCoCartesianEdge_vertex _)
  have hw : Subcomplex.lift k₁ hr₁ ≫ rightSelfTensored.toOperad q =
      Subcomplex.lift k₂ hr₂ ≫ selfTensored.toOperad q := by
    rw [rightSelfTensored.toOperad, selfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι,
      he₁, ← Category.assoc (Subcomplex.lift k₂ hr₂), Subcomplex.lift_ι, he₂, hfg]
    exact pullback.condition_assoc (f := rightModuleOfFunctor.toAlgebra qB f)
      (g := leftModuleOfFunctor.toAlgebra qC g) (g ≫ hC)
  exact ⟨pullback.lift _ _ hw, by rw [pullback.lift_fst_assoc, Subcomplex.lift_ι],
    by rw [pullback.lift_snd_assoc, Subcomplex.lift_ι]⟩

/-- **The objects of the bar construction with a square on their images** and a coCartesian edge
out of its top family are trivially fibred over the objects. -/
theorem trivialFibrations_bar (hq : IsDeltaMonoidal 1 q)
    (hω : ω ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u})
    (hhB : IsMonoidalFunctor qB q hB) (hhC : IsMonoidalFunctor qC q hC) (hfg : f ≫ hB = g ≫ hC) :
    trivialFibrations (pullback.fst
      (CartesianMonoidalCategory.lift
        (pullback.fst (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
          rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
        (pullback.snd (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
          leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC))
      (pullback.snd ((coCartesianArrows q).ι ≫
          CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q))
        (CartesianMonoidalCategory.lift
          (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
          (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω)) ≫
        CartesianMonoidalCategory.lift
          ((rightSelfTensored (selfTensored.toBase q)).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q))
          (rightSelfTensored.toOperad (selfTensored.toBase q) ≫ (selfTensored q).ι))) := by
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_toSides hq
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_sides hhB hhC hfg
  refine trivialFibrations_fst_of_comp (β := β) (m := CartesianMonoidalCategory.lift
    (pullback.fst _ _ ≫ (rightSelfTensored q).ι) (pullback.snd _ _ ≫ (selfTensored q).ι))
    (fun {K a b} h => ?_) (by rw [comp_lift, hβ₁, hβ₂])
    ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·)
      (by rw [comp_lift, ht₁, reassoc_of% ht₂])))
    (trivialFibrations_comp (trivialFibrations_top hq.isCoCartesianFibration hω) ht)
  rw [comp_lift, comp_lift] at h
  have h₁ := congrArg (· ≫ fst _ _) h
  have h₂ := congrArg (· ≫ snd _ _) h
  simp only [lift_fst, lift_snd, ← Category.assoc, cancel_mono] at h₁ h₂
  exact pullback.hom_ext h₁ h₂

/-- **On a pair the value is the tensor product**: over `[0]` the transport of the top families of
the squares on the images of `b` and `c` is `b ⊗ c`, for every tensor product of `E`. -/
theorem areNaturallyEquivalent_value {p : A ⟶ NDelta.{u} 1}
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT : IsMonoidalProduct q T)
    (hω : ω ≫ arrowEnd _ 0 = NDelta.addMarkedFirst.{u} ≫ NDelta.addMarked.{u})
    (hω₁ : ω ≫ arrowEnd _ 1 = SSet.const (NDelta.corolla 1))
    (hω₀ : ihomEdge (ω.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge)
    (hf : f ≫ qB = p) (hhB : IsMonoidalFunctor qB q hB) (hhC : IsMonoidalFunctor qC q hC)
    (hfg : f ≫ hB = g ≫ hC)
    {P : pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ⟶
      (deltaUnderlying 1 q : SSet.{u})}
    (hP : AreNaturallyEquivalent
      (pullback.fst
        (CartesianMonoidalCategory.lift
          (pullback.fst (rightModuleOfFunctor.toAlgebra qB f)
              (leftModuleOfFunctor.toAlgebra qC g) ≫
            rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
          (pullback.snd (rightModuleOfFunctor.toAlgebra qB f)
              (leftModuleOfFunctor.toAlgebra qC g) ≫
            leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC))
        (pullback.snd ((coCartesianArrows q).ι ≫
            CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q))
          (CartesianMonoidalCategory.lift
            (rightSelfTensored.source (selfTensored.toBase q) ≫ selfTensored.source q)
            (rightSelfTensored.toBase (selfTensored.toBase q) ≫ ω)) ≫
          CartesianMonoidalCategory.lift
            ((rightSelfTensored (selfTensored.toBase q)).ι ≫
              (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad q))
            (rightSelfTensored.toOperad (selfTensored.toBase q) ≫ (selfTensored q).ι)) ≫
        P ≫ (deltaUnderlying 1 q).ι)
      (pullback.snd _ _ ≫ pullback.fst _ _ ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1))
    {K : SSet.{u}} (k : K ⟶
      pullback (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g))
    (hk : k ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.toAlgebra qB f ≫ p =
      SSet.const (NDelta.pt fun _ => ⦋0⦌)) {b c : K ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hb : b ≫ (deltaUnderlying 1 q).ι =
      k ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source qB f ≫ hB)
    (hc : c ≫ (deltaUnderlying 1 q).ι =
      k ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source qC g ≫ hC) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift b c ≫ T) (k ≫ P) := by
  have hq := hT.1
  have := hq.isCoCartesianFibration.1
  have := quasicategory_fibre q (NDelta.corolla 1)
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration q
  have ht := trivialFibrations_bar hq hω hhB hhC hfg
  have hPk := hP.comp_left (k ≫ trivialFibrationSection ht)
  simp only [Category.assoc, trivialFibrationSection_comp_assoc] at hPk
  let t := k ≫ trivialFibrationSection ht ≫ pullback.snd _ _ ≫ pullback.snd _ _
  let w := k ≫ trivialFibrationSection ht ≫ pullback.snd _ _ ≫ pullback.fst _ _
  have hx := congrArg (k ≫ trivialFibrationSection ht ≫ ·) (pullback.condition
    (f := CartesianMonoidalCategory.lift
      (pullback.fst (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
        rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB)
      (pullback.snd (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g) ≫
        leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)))
  have hx₁ := congrArg (· ≫ fst _ _) hx
  have hx₂ := congrArg (· ≫ snd _ _) hx
  have hw := congrArg (k ≫ trivialFibrationSection ht ≫ pullback.snd _ _ ≫ ·) (pullback.condition
    (f := (coCartesianArrows q).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map q)))
  have hw₁ := congrArg (· ≫ fst _ _) hw
  have hw₂ := congrArg (· ≫ snd _ _) hw
  simp only [Category.assoc, trivialFibrationSection_comp_assoc, lift_fst, lift_snd]
    at hx₁ hx₂ hw₁ hw₂
  have hbase : t ≫ rightSelfTensored.toBase (selfTensored.toBase q) =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    have h := congrArg (· ≫ arrowEnd E 1 ≫ q) hx₁
    simp only [rightModuleOfFunctor.arrow, Category.assoc, reassoc_of% map_arrowEnd, hhB.1] at h
    simp only [t, Category.assoc]
    refine h.symm.trans (Eq.trans ?_ hk)
    rw [← hf]
    exact congrArg (k ≫ pullback.fst _ _ ≫ ·)
      (pullback.condition_assoc (g := rightSelfTensored.toOperad qB) qB).symm
  have hv : (w ≫ (coCartesianArrows q).ι ≫ arrowEnd E 1) ≫ q = SSet.const (NDelta.corolla 1) := by
    have h := congrArg (· ≫ arrowEnd _ 1) hw₂
    simp only [Category.assoc, map_arrowEnd, hω₁, SSet.comp_const] at h
    simpa only [w, Category.assoc] using h
  refine AreNaturallyEquivalent.trans (areNaturallyEquivalent_tensor hT
    (P := Subcomplex.lift _ (range_le_fibre q _ _ hv)) hbase (k := w ≫ (coCartesianArrows q).ι)
    (z := ω.app _ (NDelta.pt fun _ => ⦋0⦌)) hω₀ ?_
    (fun y => (vertex_mem_fullSubcomplex_iff _).1 (w.app _ y).2) ?_ ?_ ?_ ?_)
    (areNaturallyEquivalent_of_comp_ι ?_)
  · have h := congrArg (· ≫ ω) hbase
    simp only [t, Category.assoc, SSet.const_comp, ← hw₂] at h
    simpa only [w, Category.assoc] using h
  · simpa only [w, t, Category.assoc] using hw₁
  · refine hb.trans (Eq.trans ?_ ((congrArg (· ≫ arrowEnd E 0) hx₁).trans ?_))
    · simp only [Category.assoc, map_arrowEnd, rightModuleOfFunctor.arrow,
        rightModuleOfFunctor.source, rightSelfTensored.source]
    · simp only [t, Category.assoc, map_arrowEnd, rightSelfTensored.source]
  · refine hc.trans (Eq.trans ?_ ((congrArg (· ≫ arrowEnd E 0) hx₂).trans ?_))
    · simp only [Category.assoc, map_arrowEnd, leftModuleOfFunctor.arrow,
        leftModuleOfFunctor.source, selfTensored.source]
    · simp only [t, Category.assoc, selfTensored.source]
  · simp only [Subcomplex.lift_ι, Category.assoc]
  · simpa only [w, Subcomplex.lift_ι, Category.assoc] using hPk.symm

end Values

end FurtherTheory.ExteriorProduct
