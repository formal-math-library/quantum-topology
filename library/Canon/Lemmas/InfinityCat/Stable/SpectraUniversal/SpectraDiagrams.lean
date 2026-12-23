import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.PointedPullback
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams

/-!
# Spectrum objects of pointed objects are spectrum diagrams

For a quasicategory `C` with pullbacks, a spectrum object of pointed objects of `C` is a diagram
in `C` on the product of the staircase with the interval.  Restriction from spectrum diagrams on
the product of the band with the interval is a map onto the spectrum objects that lifts against
boundary inclusions, and carries the evaluation at `((0, 0), 1)` to the value at `(0, 0)` with
the base point forgotten (Lurie, *Higher algebra*, Remark 1.4.2.24).

## Main definitions and results

* `InfinityFoundations.currySwap`: diagrams on a product as diagrams of diagrams.
* `InfinityFoundations.exists_map_spectrumObjects`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band)

variable {A B C T : SSet.{u}}

/-- Diagrams on a product are diagrams of diagrams. -/
def currySwap (A B C : SSet.{u}) :
    (ihom (A ⊗ B)).obj C ≅ (ihom A).obj ((ihom B).obj C) where
  hom := MonoidalClosed.curry (MonoidalClosed.curry
    (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ (ihom.ev (A ⊗ B)).app C))
  inv := MonoidalClosed.curry
    (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (ihom.ev A).app _) ≫
      (ihom.ev B).app C)
  hom_inv_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev]
    set h : (ihom (A ⊗ B)).obj C ⟶ (ihom A).obj ((ihom B).obj C) := MonoidalClosed.curry
      (MonoidalClosed.curry (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
        (ihom.ev (A ⊗ B)).app C)) with hh
    have e₁ : A ◁ h ≫ (ihom.ev A).app _ = MonoidalClosed.curry
        (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
          (ihom.ev (A ⊗ B)).app C) :=
      (MonoidalClosed.uncurry_eq h).symm.trans (MonoidalClosed.uncurry_curry _)
    have e₂ : B ◁ (A ◁ h ≫ (ihom.ev A).app _) ≫ (ihom.ev B).app C =
        lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
          (ihom.ev (A ⊗ B)).app C :=
      (MonoidalClosed.uncurry_eq _).symm.trans ((congrArg MonoidalClosed.uncurry e₁).trans
        (MonoidalClosed.uncurry_curry _))
    ext d ⟨⟨a, b⟩, x⟩
    exact congrArg (fun φ : B ⊗ (A ⊗ (ihom (A ⊗ B)).obj C) ⟶ C => φ.app d (b, (a, x))) e₂
  inv_hom_id := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_id_eq_ev]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq ((ihom.ev A).app _)]
    set g : (ihom A).obj ((ihom B).obj C) ⟶ (ihom (A ⊗ B)).obj C := MonoidalClosed.curry
      (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (ihom.ev A).app _) ≫
        (ihom.ev B).app C) with hg
    have e₁ : (A ⊗ B) ◁ g ≫ (ihom.ev (A ⊗ B)).app C =
        lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (ihom.ev A).app _) ≫
          (ihom.ev B).app C :=
      (MonoidalClosed.uncurry_eq g).symm.trans (MonoidalClosed.uncurry_curry _)
    ext d ⟨b, a, y⟩
    exact congrArg (fun φ : (A ⊗ B) ⊗ (ihom A).obj ((ihom B).obj C) ⟶ C =>
      φ.app d ((a, b), y)) e₁

/-- A value of a diagram of diagrams of a diagram on a product. -/
theorem currySwap_hom_comp_evalAt (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (currySwap A B C).hom ≫ evalAt ((ihom B).obj C) a ≫ evalAt C b = evalAt C (a, b) := by
  have e := InfinityCat.comp_evalAt (currySwap A B C).hom a
  dsimp only [currySwap] at e ⊢
  rw [MonoidalClosed.uncurry_curry] at e
  rw [← Category.assoc, e, InfinityCat.comp_evalAt, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  ext d x
  rfl

/-- The map of a value of a family of diagrams. -/
theorem homOfVertex_curry_app (ψ : A ⊗ T ⟶ C) (G : T _⦋0⦌) :
    homOfVertex ((MonoidalClosed.curry ψ).app _ G) = lift (𝟙 A) (const G) ≫ ψ := by
  have hG : SSet.yonedaEquiv.symm G = (const G : (Δ[0] : SSet.{u}) ⟶ T) :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_const _).symm)
  rw [homOfVertex, ← yonedaEquiv_symm_comp, hG, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, lift_whiskerLeft_assoc, comp_const]

/-- The value at a vertex of the second factor of a diagram of diagrams of a diagram on a
product. -/
theorem homOfVertex_currySwap_comp_evalAt (G : ((ihom (A ⊗ B)).obj C) _⦋0⦌) (b : B _⦋0⦌) :
    homOfVertex ((currySwap A B C).hom.app _ G) ≫ evalAt C b =
      lift (𝟙 A) (const b) ≫ homOfVertex G := by
  have hid : MonoidalClosed.curry ((ihom.ev (A ⊗ B)).app C) = 𝟙 _ := by
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry]
  have hG : homOfVertex G = lift (𝟙 (A ⊗ B)) (const G) ≫ (ihom.ev (A ⊗ B)).app C := by
    rw [← homOfVertex_curry_app, hid]
    rfl
  rw [hG, currySwap, homOfVertex_curry_app, InfinityCat.comp_evalAt,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d a
  rfl

/-- Evaluation is natural in the target. -/
theorem map_comp_evalAt (f : B ⟶ C) (a : A _⦋0⦌) :
    (ihom A).map f ≫ evalAt C a = evalAt B a ≫ f := by
  rw [InfinityCat.comp_evalAt, ← Category.id_comp ((ihom A).map f),
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
  rfl

/-- Every vertex of the band lies on the staircase. -/
theorem exists_staircaseToBand_eq (p : (nerve Band.{u}) _⦋0⦌) :
    ∃ s : (staircase.{u} : SSet.{u}) _⦋0⦌, staircaseToBand.app _ s = p := by
  let z : ComposableArrows Band.{u} 0 := p
  let a : ℕ × ℕ := (z.obj 0).down.1
  have ha : a.1 ≤ a.2 + 1 ∧ a.2 ≤ a.1 + 1 := (z.obj 0).down.2
  refine ⟨⟨nerveEquiv.symm ⟨a⟩, min a.1 a.2, fun _ ↦ ?_⟩, nerve.ext_of_isThin ?_⟩
  · show min a.1 a.2 ≤ a.1 ∧ a.1 ≤ min a.1 a.2 + 1 ∧ min a.1 a.2 ≤ a.2 ∧ a.2 ≤ min a.1 a.2 + 1
    omega
  · funext i
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    rfl

variable [Quasicategory C]

/-- A square of pointed objects is a loop square exactly when the square under the forgetful
functor is a pullback square with terminal corners off the diagonal. -/
theorem mem_loopDiagrams_pointedObjectCategory_iff
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj (pointedObjectCategory C : SSet.{u})) _⦋0⦌)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hz : homOfVertex F ≫ pointedObjectCategory.forget C = z) :
    F ∈ (loopDiagrams (pointedObjectCategory C : SSet.{u})).obj (op ⦋0⦌) ↔
      IsHomTerminal C (z.app _ (unitSquareVertex 0 1)) ∧
        IsHomTerminal C (z.app _ (unitSquareVertex 1 0)) ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  subst hz
  rw [loopDiagrams, vertex_mem_fullSubcomplex_iff_pred]
  show (IsExactTriangle _ F ∧ IsZeroVertex _ _) ↔ _
  rw [IsExactTriangle, squareCorner, squareCorner, InfinityCat.isZeroVertex_pointedObject_iff,
    InfinityCat.isZeroVertex_pointedObject_iff,
    InfinityCat.isPullbackSquare_pointedObject_iff hC]
  exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- A diagram on the cylinder of the band is a spectrum diagram exactly when its restriction to
the cylinder of the staircase is a spectrum object of pointed objects. -/
theorem mem_spectrumDiagrams_iff
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (G : ((ihom (nerve Band.{u} ⊗ Δ[1])).obj C) _⦋0⦌) :
    G ∈ (spectrumDiagrams C).obj (op ⦋0⦌) ↔
      ∃ H : (spectra.objects (pointedObjectCategory C : SSet.{u}) : SSet.{u}) _⦋0⦌,
        ((spectra.objects (pointedObjectCategory C : SSet.{u})).ι ≫
          (ihom _).map (pointedObjectCategory C).ι).app _ H =
            ((currySwap _ _ C).hom ≫ (MonoidalClosed.pre staircaseToBand.{u}).app _).app _ G := by
  let P := pointedObjectCategory C
  let F := ((currySwap (nerve Band.{u}) Δ[1] C).hom ≫
    (MonoidalClosed.pre staircaseToBand.{u}).app _).app _ G
  have hF : ∀ b, homOfVertex F ≫ evalAt C b =
      staircaseToBand ≫ lift (𝟙 _) (const b) ≫ homOfVertex G := fun b => by
    rw [show F = ((MonoidalClosed.pre staircaseToBand.{u}).app _).app _
      ((currySwap _ _ C).hom.app _ G) from rfl, homOfVertex_pre_app_vertex, Category.assoc,
      homOfVertex_currySwap_comp_evalAt]
  have hFs : ∀ s b, (evalAt C b).app _ ((homOfVertex F).app _ s) =
      (homOfVertex G).app _ (staircaseToBand.app _ s, b) := fun s b => by
    refine (congrArg (fun φ : (staircase.{u} : SSet.{u}) ⟶ C => φ.app _ s) (hF b)).trans ?_
    exact congrArg ((homOfVertex G).app _) (Prod.ext rfl
      (InfinityCat.const_app_vertex b (staircaseToBand.app _ s)))
  have hsquare : ∀ k, (staircaseSquare k ≫ homOfVertex F) ≫
      evalAt C (stdSimplex.obj₀Equiv.symm 1) = bandSquare k ≫ homOfVertex G := fun k => by
    rw [bandSquare, Category.assoc, hF, Category.assoc, Category.assoc]
    rfl
  have key : ∀ (H : ((ihom (staircase.{u} : SSet.{u})).obj (P : SSet.{u})) _⦋0⦌),
      homOfVertex H ≫ P.ι = homOfVertex F →
      (H ∈ (spectra.objects (P : SSet.{u})).obj (op ⦋0⦌) ↔
        ∀ k, IsHomTerminal C ((bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 0 1)) ∧
          IsHomTerminal C ((bandSquare k ≫ homOfVertex G).app _ (unitSquareVertex 1 0)) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map (bandSquare k ≫ homOfVertex G))
            ((unitSquareTriangle 1 0).map (bandSquare k ≫ homOfVertex G))) := fun H hH => by
    rw [spectra.objects, InfinityCat.vertex_mem_fullSubcomplex_iff]
    refine forall_congr' fun k => mem_loopDiagrams_pointedObjectCategory_iff hC _ _ ?_
    rw [homOfVertex_pre_app_vertex, pointedObjectCategory.forget, ← hsquare k, ← hH]
    simp only [Category.assoc]
    rfl
  have hmap : ∀ H : ((ihom (staircase.{u} : SSet.{u})).obj (P : SSet.{u})) _⦋0⦌,
      ((ihom _).map P.ι).app _ H = F ↔ homOfVertex H ≫ P.ι = homOfVertex F := fun H => by
    have e : ((ihom _).map P.ι).app _ H = diagramVertex (homOfVertex H ≫ P.ι) := by
      conv_lhs => rw [← diagramVertex_homOfVertex_eq H, diagramVertex, ← SSet.yonedaEquiv_comp,
        ← MonoidalClosed.curry_natural_right, Category.assoc]
      rfl
    rw [e]
    exact ⟨fun h => diagramVertex_injective (h.trans (diagramVertex_homOfVertex_eq F).symm),
      fun h => (congrArg diagramVertex h).trans (diagramVertex_homOfVertex_eq F)⟩
  rw [spectrumDiagrams, InfinityCat.vertex_mem_fullSubcomplex_iff]
  constructor
  · rintro ⟨h₀, hk⟩
    obtain ⟨h, hh⟩ := (SSet.isFullInclusion_fullSubcomplex _).exists_lift (homOfVertex F)
      (i := P.ι) fun s => ⟨⟨(homOfVertex F).app _ s,
        (InfinityCat.mem_pointedObjectCategory_iff _).2 (by
          rw [← evalAt_app_eq_homOfVertex_app]
          exact (congrArg (IsHomTerminal C) (hFs s _)).mpr (h₀ _))⟩, rfl⟩
    have hH : homOfVertex (diagramVertex h) ≫ P.ι = homOfVertex F := by
      rw [homOfVertex_diagramVertex_eq]
      exact hh
    exact ⟨⟨diagramVertex h, (key _ hH).2 hk⟩, (hmap _).2 hH⟩
  · rintro ⟨⟨H, hH⟩, e⟩
    have hH' := (hmap H).1 e
    refine ⟨fun p => ?_, (key H hH').1 hH⟩
    obtain ⟨s, rfl⟩ := exists_staircaseToBand_eq p
    rw [← hFs, ← hH', evalAt_app_eq_homOfVertex_app]
    exact (InfinityCat.mem_pointedObjectCategory_iff _).1 ((homOfVertex H).app _ s).2

/-- **Spectrum diagrams map onto spectrum objects of pointed objects** by a map that lifts
against boundary inclusions. -/
theorem exists_map_spectrumObjects
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y) :
    ∃ ψ : (spectrumDiagrams C : SSet.{u}) ⟶
        (spectra.objects (pointedObjectCategory C : SSet.{u}) : SSet.{u}),
      ψ ≫ (spectra.objects (pointedObjectCategory C : SSet.{u})).ι ≫
          evalAt _ (staircaseVertex 0) ≫ pointedObjectCategory.forget C =
        (spectrumDiagrams C).ι ≫ evalAt C
          ((ι₁ : nerve Band.{u} ⟶ nerve Band.{u} ⊗ Δ[1]).app _
            (staircaseToBand.app _ (staircaseVertex 0))) ∧
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ψ := by
  let P := pointedObjectCategory C
  let SO := spectra.objects (P : SSet.{u})
  let D := spectrumDiagrams C
  let r := (currySwap (nerve Band.{u}) Δ[1] C).hom ≫
    (MonoidalClosed.pre staircaseToBand.{u}).app _
  have hi : IsFullInclusion ((ihom (staircase.{u} : SSet.{u})).map P.ι) :=
    (SSet.isFullInclusion_fullSubcomplex _).ihom _
  have hG : ∀ G : (D : SSet.{u}) _⦋0⦌, ∃ H : (SO : SSet.{u}) _⦋0⦌,
      (SO.ι ≫ (ihom _).map P.ι).app _ H = r.app _ G.1 :=
    fun G => (mem_spectrumDiagrams_iff hC G.1).1 G.2
  obtain ⟨ψ₀, hψ₀⟩ := hi.exists_lift (D.ι ≫ r) fun G => (hG G).imp' _ fun H hH => hH
  have hle : Subcomplex.range ψ₀ ≤ SO := InfinityCat.range_le_fullSubcomplex _ fun G => by
    obtain ⟨H, hH⟩ := hG G
    have e : ψ₀.app _ G = H.1 := hi.app_injective
      ((congrArg (fun φ : (D : SSet.{u}) ⟶ _ => φ.app _ G) hψ₀).trans hH.symm)
    rw [e]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 H.2
  let ψ := Subcomplex.lift ψ₀ hle
  have hψ : ψ ≫ SO.ι ≫ (ihom _).map P.ι = D.ι ≫ r := by
    rw [Subcomplex.lift_ι_assoc, hψ₀]
  refine ⟨ψ, ?_, fun n => ⟨fun {σ τ} sq => ?_⟩⟩
  · have e : SO.ι ≫ evalAt (P : SSet.{u}) (staircaseVertex 0) ≫ pointedObjectCategory.forget C =
        (SO.ι ≫ (ihom _).map P.ι) ≫ evalAt _ (staircaseVertex 0) ≫
          evalAt C (stdSimplex.obj₀Equiv.symm 1) := by
      rw [pointedObjectCategory.forget, Category.assoc, ← Category.assoc ((ihom _).map P.ι),
        map_comp_evalAt]
      rfl
    rw [e, ← Category.assoc ψ, hψ, Category.assoc, Category.assoc,
      ← Category.assoc ((MonoidalClosed.pre staircaseToBand.{u}).app _), pre_comp_evalAt,
      currySwap_hom_comp_evalAt]
    exact congrArg (fun v => D.ι ≫ evalAt C v)
      (Prod.ext rfl (InfinityCat.const_app_vertex (stdSimplex.obj₀Equiv.symm 1)
        (staircaseToBand.app _ (staircaseVertex 0))).symm)
  · have := hasLiftingProperty_pre_staircaseToBand (X := (ihom Δ[1]).obj C) n
    have : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι r := inferInstance
    have sq' : CommSq (σ ≫ D.ι) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι r
        (τ ≫ SO.ι ≫ (ihom _).map P.ι) := ⟨by rw [Category.assoc, ← hψ, sq.w_assoc]⟩
    have hl : Subcomplex.range sq'.lift ≤ D := InfinityCat.range_le_fullSubcomplex _ fun y =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((mem_spectrumDiagrams_iff hC _).2
        ⟨τ.app _ y, (congrArg (fun φ : Δ[n] ⟶ _ => φ.app _ y) sq'.fac_right).symm⟩)
    refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
    · rw [← cancel_mono D.ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
    · have := hi.mono
      rw [← cancel_mono (SO.ι ≫ (ihom _).map P.ι), Category.assoc, hψ, Subcomplex.lift_ι_assoc,
        sq'.fac_right]

end InfinityFoundations
