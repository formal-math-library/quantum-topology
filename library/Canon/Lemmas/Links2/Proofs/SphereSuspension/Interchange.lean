import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Interchange.Comparison
import Canon.Published2.SphereSuspension

/-!
# The levels of the coherent map to the smash products with spheres

The proofs on invertible theories compare the shifts `Σ^m E` of a spectrum with its smash products
`E ∧ S^m` by one homotopy coherent map of spectra.

* `Published2.Links.SphereSuspension.interchange_app`: on the level `m` it is the official
  suspension isomorphism `Ω^∞ (Σ^m E) → Ω^∞ (E ∧ S^m)`, followed by the automorphism of `E ∧ S^m`
  that reflects the coordinates of the sphere and reads them backwards.

The official suspension isomorphism is a map of infinite loop spaces for every `m` and no more.  The
homotopies that make the maps of all levels one coherent map belong to the proofs alone: they are
the quarter turns `CobordismProgram.interchange.turnLoop` of two coordinates.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial
open CobordismProgram hiding sphereSmash
open scoped unitInterval Topology

noncomputable section

namespace Published2.Links.SphereSuspension

open Published2.SphereSuspension

variable (E : SequentialSpectrum.{0}) (m : ℕ)

/-- A point of the cube, reflected in every coordinate and read backwards. -/
private def turn (v : Fin m → I) (i : Fin m) : I :=
  σ (v i.rev)

/-- The boundary of the cube is kept. -/
private theorem turn_mem {v : Fin m → I} (h : v ∈ Cube.boundary (Fin m)) :
    turn m v ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.rev, by simpa [turn, or_comm] using hi⟩

/-- Reflecting and reading backwards twice is the identity. -/
private theorem turn_turn (v : Fin m → I) : turn m (turn m v) = v := by
  funext i
  simp [turn]

/-- The map is continuous. -/
private theorem continuous_turn : Continuous (turn m) :=
  continuous_pi fun _ => unitInterval.continuous_symm.comp (continuous_apply _)

/-- The map of `E ∧ S^m` that reflects the coordinates of the sphere and reads them backwards. -/
private def turnMap : sphereSmash E m ⟶ sphereSmash E m where
  app _ := ⟨Quot.map (fun p => (p.1, turn m p.2)) fun _ _ h =>
      ⟨h.1.imp id (turn_mem m), h.2.imp id (turn_mem m)⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk ((continuous_turn m).comp continuous_snd)))⟩
  app_base _ := E.smashSpace_eq_base 0 (Or.inl rfl)
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- It is an involution. -/
private theorem turnMap_turnMap : turnMap E m ≫ turnMap E m = 𝟙 _ :=
  SequentialSpectrum.hom_ext fun _ => Quot.ind fun p =>
    congrArg (fun v => Quot.mk _ (p.1, v)) (turn_turn m p.2)

/-- The two ways to smash a loop with the sphere differ by this map. -/
private theorem smashLoop_eq (r : ℕ) :
    TopCat.ofHom (interchange.smashLoop E m r (m + r) rfl) =
      smashLoop E m r ≫ loopStageMap (turnMap E m) (m + r) := by
  refine TopCat.hom_ext (ContinuousMap.ext fun γ => GenLoop.ext _ _ fun z => ?_)
  refine congrArg (fun v => Quot.mk _ (γ.1 (firstPart z), v)) (funext fun i => ?_)
  exact congrArg (fun j => σ (z j)) (Fin.ext (by simp; omega))

/-- The comparisons of infinite loop spaces differ by this map. -/
private theorem level_eq :
    interchange.level E m = comparison E m ≫ infiniteLoop.map (turnMap E m) := by
  refine colimit.hom_ext fun r => (colimit.ι_desc (interchange.levelCocone E m) r).trans (.symm ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (colimit.ι_desc (smashCocone E m) r)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (ι_colimMap (loopSystemMap (turnMap E m)) (m + r))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((TopCat.toSSet.map_comp _ _).symm.trans
    (congrArg TopCat.toSSet.map (smashLoop_eq E m r).symm)))

/-- The level `m` of the coherent map from the stabilisation of `E` to the infinite loop spaces of
the spectra `E ∧ S^m` is the official comparison `Ω^∞ (Σ^m E) → Ω^∞ (E ∧ S^m)`, followed by the
automorphism `[x, (v_1, …, v_m)] ↦ [x, (1 - v_m, …, 1 - v_1)]` of `E ∧ S^m`. -/
theorem interchange_app :
    ∃ ρ : sphereSmash E m ≅ sphereSmash E m,
      (∀ (n : ℕ) (x : E.space n) (v : Fin m → I),
        SequentialSpectrum.Hom.app ρ.hom n (Quot.mk _ (x, v)) =
          Quot.mk _ (x, fun i => σ (v i.rev))) ∧
      (interchange E).app m = fst _ _ ≫ comparison E m ≫ infiniteLoop.map ρ.hom :=
  ⟨⟨turnMap E m, turnMap E m, turnMap_turnMap E m, turnMap_turnMap E m⟩, fun _ _ _ => rfl,
    congrArg (fst _ _ ≫ ·) (level_eq E m)⟩

end Published2.Links.SphereSuspension
