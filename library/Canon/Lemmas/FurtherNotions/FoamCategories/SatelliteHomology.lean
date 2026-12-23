/-
The homology of satellite functors.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.GeneratorUniqueness
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Satellites
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology

/-!
# The homology of satellite functors

A functor from tuples of colours to bigraded vector spaces that is linear in each colour, has the
homologies of the cables of a framed link as values and takes dots and annuli to the maps that they
induce on homology is the homology of the satellite functor of the link.

## Main results

* `FurtherNotions.SatelliteHomology.exists_agreement`: markings agree in every normalisation.
* `FurtherNotions.SatelliteHomology.nonempty_iso`: **the functor is the homology of the satellite
  functor**.
-/

open CategoryTheory BarNatan FoamCat

noncomputable section

namespace FurtherNotions.SatelliteHomology

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {ν : Option (ℤ → ℤ × ℤ)}

/-- **Any two markings of a framed tangle agree**, in every normalisation. -/
theorem exists_agreement {u v : List Bool} {T : FramedTangle r u v} (M M' : TangleMarking T)
    (hM : ∀ t m, towerAfter u.length (M.colourTower t m ν) = v.length)
    (hM' : ∀ t m, towerAfter u.length (M'.colourTower t m ν) = v.length) :
    ∃ (e : ∀ t m, towerObj k u.length (M.colourTower t m ν) (hM t m) ≅
        towerObj k u.length (M'.colourTower t m ν) (hM' t m)) (δ : Fin r → (Fin r → ℕ) → kˣ),
      ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ),
        a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
        (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) → ∀ f f',
          M.IsGeneratorMap g t t' m m' i a (hM t m) (hM t' m') f →
          M'.IsGeneratorMap g t t' m m' i a (hM' t m) (hM' t' m') f' →
          ∃ c : kˣ, (g = .dot → c = δ i m) ∧
            f ≫ (e t' m').hom = (c : k) • ((e t m).hom ≫ f') := by
  obtain ⟨e, δ, he⟩ := M.agree k M'
  have H := fun t {m w} (hw : cableWrithe T.layers m = w) =>
    M.isHeadShift_colourTower ν none t hw
  have H' := fun t {m w} (hw : cableWrithe T.layers m = w) =>
    M'.isHeadShift_colourTower ν none t hw
  have h0 := M.towerAfter_colourTower
  have h0' := M'.towerAfter_colourTower
  let E (t m) : towerArrow k u.length (M.colourTower t m) (h0 t m) ≅
      towerArrow k u.length (M'.colourTower t m) (h0' t m) :=
    ⟨(e t m).hom, (e t m).inv, (e t m).hom_inv_id, (e t m).inv_hom_id⟩
  let e' (t m) : towerArrow k u.length (M.colourTower t m ν) (hM t m) ≅
      towerArrow k u.length (M'.colourTower t m ν) (hM' t m) :=
    { hom := (headHom (H t rfl) (H' t rfl)).symm (E t m).hom
      inv := (headHom (H' t rfl) (H t rfl)).symm (E t m).inv
      hom_inv_id := (headHom (hS₁ := h0 t m) (hS₁' := h0 t m) (H t rfl) (H t rfl)).injective (by
        rw [headHom_comp _ (H' t rfl) (hS₁' := h0' t m), Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, headHom_id, Iso.hom_inv_id])
      inv_hom_id := (headHom (hS₁ := h0' t m) (hS₁' := h0' t m) (H' t rfl) (H' t rfl)).injective
        (by
          rw [headHom_comp _ (H t rfl) (hS₁' := h0 t m), Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, headHom_id, Iso.inv_hom_id]) }
  have he' : ∀ t m w (hw : cableWrithe T.layers m = w),
      headHom (H t hw) (H' t hw) (e' t m).hom = (E t m).hom := by
    rintro t m _ rfl
    exact Equiv.apply_symm_apply _ _
  have key : ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ),
      a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
      (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) →
      ∀ (f : towerArrow k u.length (M.colourTower t m ν) (hM t m) ⟶
          towerArrow k u.length (M.colourTower t' m' ν) (hM t' m'))
        (f' : towerArrow k u.length (M'.colourTower t m ν) (hM' t m) ⟶
          towerArrow k u.length (M'.colourTower t' m' ν) (hM' t' m')),
        M.IsGeneratorMap g t t' m m' i a (hM t m) (hM t' m') f →
        M'.IsGeneratorMap g t t' m m' i a (hM' t m) (hM' t' m') f' →
        ∃ c : kˣ, (g = .dot → c = δ i m) ∧
          f ≫ (e' t' m').hom = (c : k) • ((e' t m).hom ≫ f') := by
    intro g i a b t t' m m' hn hm hd ho f f' hf hf'
    have hw : cableWrithe T.layers m' = cableWrithe T.layers m :=
      (cableWrithe_congr _ (odd_generator_iff g hn hm fun j hj => (ho j hj).2)).symm
    obtain ⟨c, hc, p⟩ := he g i a b t t' m m' hn hm hd ho _ _
      (isGeneratorMap_iff.1 (hf.headHom (ν' := none) (hX' := h0 t m) (hY' := h0 t' m') rfl hw))
      (isGeneratorMap_iff.1 (hf'.headHom (ν' := none) (hX' := h0' t m) (hY' := h0' t' m') rfl hw))
    refine ⟨c, hc, (headHom (hS₁ := h0 t m) (hS₁' := h0' t' m') (H t rfl) (H' t' hw)).injective ?_⟩
    rw [headHom_smul, headHom_comp _ (H t' hw) (hS₁' := h0 t' m'),
      headHom_comp _ (H' t rfl) (hS₁' := h0' t m), he' t' m' _ hw, he' t m _ rfl]
    exact p
  exact ⟨fun t m => ⟨(e' t m).hom, (e' t m).inv, (e' t m).hom_inv_id, (e' t m).inv_hom_id⟩, δ, key⟩

instance : (tautologicalHomology k).Additive :=
  ⟨funext fun p => ((linearCoyoneda k (TangleHomotopyCategory k 0)).obj
    (Opposite.op ((tangleClass k 0).obj
      (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1))).map_add⟩

instance : (tautologicalHomology k).Linear k :=
  ⟨fun f c => funext fun p => ((linearCoyoneda k (TangleHomotopyCategory k 0)).obj
    (Opposite.op ((tangleClass k 0).obj
      (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1))).map_smul c f⟩

/-- **The functor of cables to bigraded vector spaces is the homology of the satellite functor.** -/
theorem nonempty_iso {T : FramedTangle r [] []}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0} (hΦ : IsSatelliteFunctor T Φ ν)
    (F : KirbyColour.MultilinearFunctor k r) (M : TangleMarking T)
    (hM : ∀ t m, towerAfter 0 (M.colourTower t m ν) = 0)
    (η : ∀ t m, F.toFunctor.obj (powerTuple k t m) ≅
      (tautologicalHomology k).obj (towerObj k 0 (M.colourTower t m ν) (hM t m)))
    (hη : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), ∃ f, M.IsGeneratorMap g t _ m _ i a (hM t m) (hM _ _) f ∧
        F.toFunctor.map (tupleGen g t m i a b hn) ≫ (η _ _).hom =
          (η t m).hom ≫ (tautologicalHomology k).map f) :
    Nonempty (F.toFunctor ≅ Φ ⋙ tautologicalHomology k) := by
  obtain ⟨hlin, M', hM', w, hw⟩ := hΦ
  obtain ⟨e, δ, he⟩ := exists_agreement (k := k) M M' hM hM'
  let G := tautologicalHomology k
  let ε (t : Fin r → ℤ) (m : Fin r → ℕ) : F.toFunctor.obj (powerTuple k t m) ≅
      (Φ ⋙ G).obj (powerTuple k t m) := η t m ≪≫ G.mapIso (e t m ≪≫ (w t m).symm)
  have key : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), ∃ c : kˣ, (g = .dot → c = δ i m) ∧
        F.toFunctor.map (tupleGen g t m i a b hn) ≫ (ε _ _).hom =
          (c : k) • ((ε t m).hom ≫ (Φ ⋙ G).map (tupleGen g t m i a b hn)) := by
    intro g t m i a b hn
    obtain ⟨f, hf, q⟩ := hη g t m i a b hn
    obtain ⟨f', hf', q'⟩ := hw g t m i a b hn
    obtain ⟨c, hc, p⟩ := he g i a b _ _ _ _ hn (by simp) (by simp) (fun j hj => by simp [hj]) f f'
      hf hf'
    have q'' : f' ≫ (w _ _).inv = (w t m).inv ≫ Φ.map (tupleGen g t m i a b hn) := by
      rw [Iso.comp_inv_eq, Category.assoc, q', Iso.inv_hom_id_assoc]
    refine ⟨c, hc, ?_⟩
    have hG : G.map f ≫ G.map ((e _ _).hom ≫ (w _ _).inv) = (c : k) •
        (G.map ((e t m).hom ≫ (w t m).inv) ≫ G.map (Φ.map (tupleGen g t m i a b hn))) := by
      rw [← G.map_comp, ← G.map_comp, ← G.map_smul, reassoc_of% p, Linear.smul_comp,
        Category.assoc, Category.assoc, q'']
    simp only [ε, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.comp_map]
    rw [reassoc_of% q, hG, Linear.comp_smul, Category.assoc]
  refine nonempty_iso_of_generators F.linearInEach (LinearInEach.comp (Φ := Φ) hlin G) ε δ
    (fun g t m i a b hn _ => ?_) fun t m i a b hn => ?_
  · obtain ⟨c, -, p⟩ := key g t m i a b hn
    exact ⟨c, p⟩
  · obtain ⟨c, hc, p⟩ := key .dot t m i a b hn
    rw [← hc rfl]
    exact p

end FurtherNotions.SatelliteHomology

end
