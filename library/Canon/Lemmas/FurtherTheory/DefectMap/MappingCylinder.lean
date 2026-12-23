import Canon.Lemmas.FurtherTheory.DefectMap.Reflect
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Maps of defect data and mapping cylinders

* `FurtherTheory.DefectMap.map_isoHom`: a map of defect data carries mapping cylinders to mapping
  cylinders.
* `FurtherTheory.DefectMap.exists_map_isoHom_eq`: an injective one reflects them.
-/

open DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect FurtherTheory.PointDefects

noncomputable section

universe u

namespace FurtherTheory.DefectMap

variable {n : ℕ} {D D' : DefectTQFT.DefectData.{u} n} (h : DefectMap D D') {X Y : DefectObj D}

/-- A map of defect data carries mapping cylinders to mapping cylinders. -/
theorem map_isoHom (e : Iso X.complex Y.complex) :
    h.functor.map (isoHom e) =
      isoHom (M := h.functor.obj X) (N := h.functor.obj Y) (e.mapLabel h.label) := by
  obtain ⟨U, hU⟩ := exists_mapCylinder e
  rw [← toHom_eq_isoHom hU]
  obtain ⟨a, hi, ho⟩ := hU
  have key : ∀ {Z Z' : DefectObj D} {m m' : ℕ → ℕ} {f : Z.complex.Space → Z'.complex.Space}
      {f' : (h.obj Z).complex.Space → (h.obj Z').complex.Space}, IsAlong a m m' f →
      (∀ x, (f' x).1 = (f (Homeomorph.setCongr (points_mapLabel h.label Z.complex) x)).1) →
      IsAlong (a.mapLabel h.label) m m' f' := fun {Z Z' m m' f f'} k hf x y hy => by
    have := k (Homeomorph.setCongr (points_mapLabel h.label Z.complex) x)
      (Homeomorph.setCongr (points_mapLabel h.label U.complex) y)
      (hy.trans (by rw [show (h.obj Z).complex.vertexFinset = Z.complex.vertexFinset from
        vertexFinset_mapLabel h.label Z.complex]; rfl))
    refine this.trans ?_
    rw [hf, show (h.obj Z').complex.vertexFinset = Z'.complex.vertexFinset from
      vertexFinset_mapLabel h.label Z'.complex]
  have hcyl : IsoAlong (h.bordism U).toPrebordism (h.prebordism (.cylinder Y))
      (e.mapLabel h.label).toHomeomorph id :=
    ⟨a.mapLabel h.label, key hi fun _ => rfl, key ho fun _ => rfl⟩
  rw [prebordism_cylinder] at hcyl
  exact toHom_eq_isoHom (U := h.bordism U) hcyl

/-- A mapping cylinder between relabelled objects is a relabelled mapping cylinder if no labels are
identified. -/
theorem exists_map_isoHom_eq (hf : ∀ i, Function.Injective (h.label i))
    (e : Iso (h.functor.obj X).complex (h.functor.obj Y).complex) :
    ∃ e' : Iso X.complex Y.complex, h.functor.map (isoHom e') = isoHom e :=
  ⟨isoOfMapLabel hf e, (h.map_isoHom _).trans (isoHom_congr rfl)⟩

end FurtherTheory.DefectMap
