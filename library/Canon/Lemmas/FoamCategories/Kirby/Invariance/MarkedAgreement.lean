/-
Markings whose cables and generator maps agree give isomorphic satellite functors.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusMovies
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Rigidity

/-!
# Agreement of markings

Two marked framed tangles agree when their cables are isomorphic so that dots correspond up to a
scalar that depends on the component and the numbers of parallels only, and the maps of annuli
up to scalars.  Agreement is an equivalence, and satellite functors of agreeing markings are
isomorphic.

## Main definitions

* `FoamCat.TangleMarking.Agree`: agreement of markings.

## Main results

* `FoamCat.TangleMarking.Agree.refl`, `.symm`, `.trans`: an equivalence.
* `FoamCat.TangleMarking.Agree.nonempty_iso`: isomorphic satellite functors.
-/

noncomputable section

open CategoryTheory BarNatan

namespace FoamCat

variable {k : Type} [Field k]

/-- A dot map is determined by its strand, its place and the towers. -/
theorem IsDotMap.unique {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f f' : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsDotMap p pos S S' hS hS' f) (h' : IsDotMap p pos S S' hS hS' f') : f = f' := by
  obtain ⟨pre, post, a, q, hp, rfl, eS', h₁, h₂, hpre, rfl⟩ := h
  obtain ⟨pre', post', a', q', hp', eS, eS'', h₁', h₂', hpre', rfl⟩ := h'
  obtain ⟨rfl, e⟩ := List.append_inj eS (hpre.trans hpre'.symm)
  simp only [List.cons.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := e
  rfl

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T T' T'' : FramedTangle r u v}

/-- **Maps of a generator differ by a unit**, those of a dot are equal. -/
theorem exists_unit_of_isGenMap (M : TangleMarking T) (g : DottedTLGen) {i : Fin r} {a b : ℕ}
    {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (hn : a + g.dom + b = m i)
    (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) {f f' : M.cableObj k t m ⟶ M.cableObj k t' m'}
    (hf : M.IsGenMap g i a t t' m m' f) (hf' : M.IsGenMap g i a t t' m m' f') :
    ∃ c : kˣ, (g = .dot → c = 1) ∧ f = (c : k) • f' := by
  rcases g with ⟨⟩ | _ | _
  · exact ⟨1, fun _ => rfl, by rw [Units.val_one, one_smul]; exact IsDotMap.unique hf hf'⟩
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    obtain ⟨c, hc⟩ := M.exists_unit_of_isBirthMovie i (by omega) (by omega) (by omega)
      (fun l hl => ⟨(ho l hl).1.symm, (ho l hl).2.symm⟩) hf hf'
    exact ⟨c, nofun, hc⟩
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
    obtain ⟨c, hc⟩ := M.exists_unit_of_isDeathMovie i (by omega) (by omega) (by omega)
      (fun l hl => ho l hl) hf hf'
    exact ⟨c, nofun, hc⟩

variable (k) in
/-- The two markings **agree**: isomorphisms of the cables carry the maps of each generator to
those of the other up to units, which for dots depend on the component and the numbers of
parallels only. -/
def Agree (M : TangleMarking T) (M' : TangleMarking T') : Prop :=
  ∃ (e : ∀ t m, M.cableObj k t m ≅ M'.cableObj k t m) (δ : Fin r → (Fin r → ℕ) → kˣ),
    ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ),
      a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
      (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) →
      ∀ (f : M.cableObj k t m ⟶ M.cableObj k t' m')
        (f' : M'.cableObj k t m ⟶ M'.cableObj k t' m'),
        M.IsGenMap g i a t t' m m' f → M'.IsGenMap g i a t t' m m' f' →
        ∃ c : kˣ, (g = .dot → c = δ i m) ∧
          f ≫ (e t' m').hom = (c : k) • ((e t m).hom ≫ f')

namespace Agree

variable {M : TangleMarking T} {M' : TangleMarking T'} {M'' : TangleMarking T''}

/-- A marking agrees with itself. -/
theorem refl (M : TangleMarking T) : Agree k M M := by
  refine ⟨fun _ _ => Iso.refl _, fun _ _ => 1,
    fun g i a b t t' m m' hn hm hd ho f f' hf hf' => ?_⟩
  obtain ⟨c, hc, e⟩ := M.exists_unit_of_isGenMap g hn hm hd ho hf hf'
  exact ⟨c, hc, by simpa using e⟩

/-- Agreement is symmetric. -/
theorem symm (h : Agree k M M') : Agree k M' M := by
  obtain ⟨e, δ, he⟩ := h
  refine ⟨fun t m => (e t m).symm, fun i m => (δ i m)⁻¹,
    fun g i a b t t' m m' hn hm hd ho f' f hf' hf => ?_⟩
  obtain ⟨c, hc, q⟩ := he g i a b t t' m m' hn hm hd ho f f' hf hf'
  refine ⟨c⁻¹, fun hg => by rw [hc hg], ?_⟩
  rw [← cancel_epi (e t m).hom, Iso.symm_hom, Iso.symm_hom, Linear.comp_smul,
    Iso.hom_inv_id_assoc, ← cancel_mono (e t' m').hom]
  simp [q, smul_smul]

/-- Agreement is transitive. -/
theorem trans (h : Agree k M M') (h' : Agree k M' M'') : Agree k M M'' := by
  obtain ⟨e, δ, he⟩ := h
  obtain ⟨e', δ', he'⟩ := h'
  refine ⟨fun t m => e t m ≪≫ e' t m, fun i m => δ i m * δ' i m,
    fun g i a b t t' m m' hn hm hd ho f f'' hf hf'' => ?_⟩
  obtain ⟨f', hf'⟩ := M'.exists_isGenMap (k := k) g hn hm hd ho
  obtain ⟨c, hc, q⟩ := he g i a b t t' m m' hn hm hd ho f f' hf hf'
  obtain ⟨c', hc', q'⟩ := he' g i a b t t' m m' hn hm hd ho f' f'' hf' hf''
  refine ⟨c * c', fun hg => by rw [hc hg, hc' hg], ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, q]
  simp [q', smul_smul]

end Agree

variable [CharZero k]

/-- **Satellite functors of markings that all agree are isomorphic.** -/
theorem Agree.nonempty_iso (h : ∀ (M : TangleMarking T) (M' : TangleMarking T'), Agree k M M')
    {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) (hΦ' : IsSatelliteFunctor T' Φ') : Nonempty (Φ ≅ Φ') := by
  obtain ⟨hlin, M, hM, w, hw⟩ := hΦ
  obtain ⟨hlin', M', hM', w', hw'⟩ := hΦ'
  obtain ⟨e, δ, he⟩ := h M M'
  let η (t : Fin r → ℤ) (m : Fin r → ℕ) := w t m ≪≫ e t m ≪≫ (w' t m).symm
  have key : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), ∃ c : kˣ, (g = .dot → c = δ i m) ∧
        Φ.map (tupleGen g t m i a b hn) ≫ (η _ _).hom =
          (c : k) • ((η t m).hom ≫ Φ'.map (tupleGen g t m i a b hn)) := by
    intro g t m i a b hn
    obtain ⟨f, hf, q⟩ := hw g t m i a b hn
    obtain ⟨f', hf', q'⟩ := hw' g t m i a b hn
    obtain ⟨c, hc, p⟩ := he g i a b _ _ _ _ hn (by simp) (by simp) (fun j hj => by simp [hj]) f f'
      (isGeneratorMap_iff.1 hf) (isGeneratorMap_iff.1 hf')
    have q'' : f' ≫ (w' _ _).inv = (w' t m).inv ≫ Φ'.map (tupleGen g t m i a b hn) := by
      rw [Iso.comp_inv_eq, Category.assoc, q', Iso.inv_hom_id_assoc]
    refine ⟨c, hc, ?_⟩
    simp only [η, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← q'']
    rw [reassoc_of% q, reassoc_of% p]
    simp
  refine nonempty_iso_of_generators hlin hlin' η δ (fun g t m i a b hn _ => ?_)
    fun t m i a b hn => ?_
  · obtain ⟨c, -, p⟩ := key g t m i a b hn
    exact ⟨c, p⟩
  · obtain ⟨c, hc, p⟩ := key .dot t m i a b hn
    rw [← hc rfl]
    exact p

end TangleMarking

end FoamCat

end
