/-
The free spectra on the sphere of dimension zero in the proofs are the official ones.
-/
import Canon.Lemmas.CobordismProgram.SpectrumMaps.FreeSpectrum
import Canon.Lemmas.Links2.FreeSpectrum
import Canon.Lemmas.Links2.SimplicialSphere
import Canon.Published2.FreeSpectrum

/-!
# Free spectra on the sphere of dimension zero

The proofs build the free spectrum on `S⁰` at the level `n` from cubes: its level `q` is a cube of
dimension `q - n` with the boundary collapsed to a point.  Its maps to a spectrum are the vertices
of the level `n` of the spectrum, as for the official free spectrum.  So the two are isomorphic, and
the levels are the official spheres.

## Main results

* `Published2.Links.Spectrum.objIso`: the free spectra are isomorphic.
* `Published2.Links.Spectrum.nonempty_level_iso`: the levels from `n` on are the spheres.
* `Published2.Links.Spectrum.levelIso`: the levels below `n` are points.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace Published2.Links.Spectrum

open CobordismProgram.CoherentSpectrumMap CobordismProgram.FreeSpectrum
open Published2.FreeSpectrum (evaluation)

variable {n : ℕ} {E : SSet.Spectrum.{u}}

/-- The map of spectra out of the free spectrum of the proofs that a vertex of the level `n`
determines. -/
def desc (v : 𝟙_ SSet.{u} ⟶ E.X n) : obj n ⟶ E :=
  SSet.Spectrum.Hom.mk
    (fun q =>
      { app := fun k => ↾(Quot.lift
          (fun a => a.elim (baseAt E q k) fun w => iterate E (v.app k PUnit.unit) q w.2 w.1) (by
            rintro _ _ ⟨rfl, w, rfl, hw⟩
            exact iterate_boundary E _ q w.2 w.1 hw) : (level n q).obj k → (E.X q).obj k)
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun a => ?_
          obtain ⟨_ | w⟩ := a
          · exact NatTrans.naturality_apply (E.base q) θ PUnit.unit
          · exact ((map_iterate E θ _ q w.2 w.1).trans (congrArg (iterate E · q w.2 _)
              (NatTrans.naturality_apply v θ PUnit.unit).symm)).symm })
    (fun _ => rfl)
    (fun q => by
      ext k ⟨⟨_ | w⟩, e⟩
      · exact (σ_base_apply E q k e).symm
      · exact iterate_snoc E _ w.2 w.1 e)

/-- The iterated suspensions of the vertex of the level `n` are the cells. -/
private theorem iterate_cell {k : SimplexCategoryᵒᵖ} (q : ℕ) (h : n ≤ q) (w : Cube.{u} n q k) :
    iterate (obj n) (cell le_rfl (Cube.empty n k)) q h w = cell h w := by
  induction q with
  | zero =>
    obtain rfl := Nat.le_zero.1 h
    exact (iterate_self (obj 0) _ h w).trans (congrArg (cell h) (Cube.eq_empty w).symm)
  | succ q ih =>
    by_cases hq : n ≤ q
    · refine (iterate_succ (obj n) _ hq w).trans ((congrArg (fun x => ((obj n).σ q).app k
        (x, w ⟨q, hq, q.lt_succ_self⟩)) (ih hq w.init)).trans
          (congrArg (cell h) (funext fun i => ?_)))
      simp only [Cube.snoc, Cube.init]
      split_ifs with hi
      · exact congrArg w (Subtype.ext hi.symm)
      · rfl
    · obtain rfl := le_antisymm h (Nat.lt_of_not_le hq)
      exact (iterate_self (obj _) _ h w).trans (congrArg (cell h) (Cube.eq_empty w).symm)

/-- The vertex of the level `n` that is not the base point. -/
def vertex (n : ℕ) : 𝟙_ SSet.{u} ⟶ (obj n).X n where
  app k := ↾fun _ => cell le_rfl (Cube.empty n k)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact congrArg (cell le_rfl) (Cube.eq_empty _).symm

/-- Maps out of the free spectrum of the proofs are the vertices of the level `n`. -/
def descEquiv : (obj n ⟶ E) ≃ (𝟙_ SSet.{u} ⟶ E.X n) where
  toFun g := vertex n ≫ SSet.Spectrum.Hom.app g n
  invFun := desc
  left_inv g := SSet.Spectrum.Hom.ext (funext fun q => by
    ext k ⟨_ | w⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.Spectrum.Hom.base g q) k)
        PUnit.unit).symm
    · refine (hom_iterate _ g _ q w.2 w.1).symm.trans ?_
      exact congrArg ((SSet.Spectrum.Hom.app g q).app k) (iterate_cell q w.2 w.1))
  right_inv v := by
    ext k _
    exact iterate_self E _ _ _

/-- Pointed maps of the sphere of dimension zero are the vertices. -/
def sphereHomEquiv (Y : PointedSSet.{u}) :
    (Published2.FreeSpectrum.sphere 0 ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ Y.right) where
  toFun f := coprod.inl ≫ f.right
  invFun v := Under.homMk (coprod.desc v Y.hom) (coprod.inr_desc v Y.hom)
  left_inv f := by
    refine Under.UnderMorphism.ext ?_
    exact coprod.hom_ext (coprod.inl_desc _ _) ((coprod.inr_desc _ _).trans (Under.w f).symm)
  right_inv v := coprod.inl_desc _ _

/-- The functor that takes the vertices of the level `n` of a spectrum. -/
private abbrev vertices (n : ℕ) : SSet.Spectrum.{u} ⥤ Type u :=
  evaluation n ⋙ Under.forget _ ⋙ coyoneda.obj (op (𝟙_ SSet.{u}))

/-- **The free spectra agree.**  For every `n` the free spectrum at the level `n` of the proofs is
isomorphic to the official free spectrum on the sphere of dimension zero. -/
def objIso (n : ℕ) :
    obj.{u} n ≅ (Published2.FreeSpectrum.free n).obj (Published2.FreeSpectrum.sphere 0) :=
  Functor.CorepresentableBy.uniqueUpToIso (F := vertices n)
    { homEquiv := descEquiv
      homEquiv_comp := fun g f => (Category.assoc (vertex n) (SSet.Spectrum.Hom.app f n)
        (SSet.Spectrum.Hom.app g n)).symm }
    { homEquiv := ((Published2.FreeSpectrum.adjunction n).homEquiv _ _).trans (sphereHomEquiv _)
      homEquiv_comp := fun g f => by
        refine (congrArg (sphereHomEquiv _) (Adjunction.homEquiv_naturality_right _ f g)).trans ?_
        exact (Category.assoc coprod.inl _ ((evaluation n).map g).right).symm }

/-- **The levels are spheres.**  For `q ≥ n` the level `q` of the free spectrum at the level `n` of
the proofs, with its base point, is isomorphic to the official sphere of dimension `q - n`. -/
theorem nonempty_level_iso {n q : ℕ} (h : n ≤ q) : Nonempty (
    (Under.mk ((obj n).base q) : PointedSSet.{u}) ≅ Published2.FreeSpectrum.sphere (q - n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel]
  have key (K : PointedSSet.{u}) (n : ℕ) : Nonempty ((evaluation (m + n)).obj
      ((Published2.FreeSpectrum.free n).obj K) ≅
        PointedSSet.smash.obj (Published2.FreeSpectrum.sphere m, K)) := by
    induction n with
    | zero => exact SimplicialSphere.nonempty_smashSphere_iso K m
    | succ n ih => exact ih
  obtain ⟨e⟩ := key (Published2.FreeSpectrum.sphere 0) n
  obtain ⟨e'⟩ := SimplicialSphere.nonempty_smash_zero_iso (Published2.FreeSpectrum.sphere m)
  exact ⟨(evaluation (m + n)).mapIso (objIso n) ≪≫ e ≪≫ e'⟩

/-- For `q < n` the level `q` of the free spectrum at the level `n` of the proofs is a point. -/
def levelIso {n q : ℕ} (h : q < n) : level.{u} n q ≅ 𝟙_ SSet.{u} where
  hom := toUnit _
  inv := (obj n).base q
  hom_inv_id := by
    ext k ⟨_ | w⟩
    · rfl
    · exact absurd w.2 h.not_ge
  inv_hom_id := toUnit_unique _ _

end Published2.Links.Spectrum
