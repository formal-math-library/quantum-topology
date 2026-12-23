/-
The homology of satellite functors, recognised by the maps of dots and annuli.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.MarkedSatellite
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ProportionalGenerators

/-!
# Recognising the homology of satellite functors

A multilinear functor is the homology of a satellite functor if its values and the homologies of the
towers of cables have the same images in spaces that depend only on the numbers of parallels, and
the maps of annuli and dots correspond there up to scalars.

## Main results

* `FoamCat.IsSatelliteFunctor.nonempty_iso_of_embeddings`.
-/

open CategoryTheory BarNatan
open Function (Injective)
open FoamCat.KirbyColour

noncomputable section

namespace FoamCat

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []}
  {ν : Option (ℤ → ℤ × ℤ)} {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
  {M : TangleMarking T} {hM : ∀ t m, towerAfter 0 (M.colourTower t m ν) = 0}
  {F : MultilinearFunctor k r} {V : (Fin r → ℕ) → Type*} [∀ m, AddCommGroup (V m)]
  [∀ m, Module k (V m)] {a : ∀ t m p, F.toFunctor.obj (powers k t m) p →ₗ[k] V m}
  {b : ∀ t m p, (tautologicalHomology k).obj
    (towerObj k 0 (M.colourTower t m ν) (hM t m)) p →ₗ[k] V m}

/-- **A multilinear functor is the homology of a satellite functor** if the values of both lie in
common spaces, with the same images, where the maps of annuli are multiples of the same maps, and so
are the maps of the dots on the first parallels, by units that do not depend on the shifts. -/
theorem IsSatelliteFunctor.nonempty_iso_of_embeddings (hΦ : IsSatelliteFunctor T Φ ν)
    (ha : ∀ t m p, Injective (a t m p)) (hb : ∀ t m p, Injective (b t m p))
    (hab : ∀ t m p, LinearMap.range (a t m p) = LinearMap.range (b t m p))
    (hcup : ∀ t m i j, ∀ hj : j ≤ m i, ∃ f,
      M.IsGeneratorMap .cup t t m (addPair m i) i j (hM t m) (hM t (addPair m i)) f ∧
        ∃ (U : V m →ₗ[k] V (addPair m i)) (x y : k), ∀ p,
          (∀ v, a t _ p (F.toFunctor.map (cupAt t m i j hj) p v) = x • U (a t m p v)) ∧
            ∀ v, b t _ p ((tautologicalHomology k).map f p v) = y • U (b t m p v))
    (hcap : ∀ t m i j, ∀ hj : j ≤ m i, ∃ f,
      M.IsGeneratorMap .cap t t (addPair m i) m i j (hM t (addPair m i)) (hM t m) f ∧
        ∃ (U : V (addPair m i) →ₗ[k] V m) (x y : k), ∀ p,
          (∀ v, a t m p (F.toFunctor.map (capAt t m i j hj) p v) = x • U (a t _ p v)) ∧
            ∀ v, b t m p ((tautologicalHomology k).map f p v) = y • U (b t _ p v))
    (hdot : ∀ m i, ∀ h : 0 < m i, ∃ (U : V m →ₗ[k] V m) (c : kˣ), ∀ t, ∃ f,
      M.IsGeneratorMap .dot t (t - Pi.single i 2) m m i 0 (hM t m) (hM (t - Pi.single i 2) m) f ∧
        ∀ p, (∀ v, a _ m p (F.toFunctor.map (KirbyColour.dotAt t m ⟨i, ⟨0, h⟩⟩) p v) =
            (c : k) • U (a t m p v)) ∧
          ∀ v, b _ m p ((tautologicalHomology k).map f p v) = U (b t m p v)) :
    Nonempty (F.toFunctor ≅ Φ ⋙ tautologicalHomology k) := by
  obtain ⟨e, δ, he⟩ := hΦ.exists_iso_of_marking M hM
  let H := tautologicalHomology k
  let Φ' := MultilinearFunctor.ofLinearInEach (Φ ⋙ H) (LinearInEach.comp (Φ := Φ) hΦ.1 H)
  let b' (t m p) : Φ'.toFunctor.obj (powers k t m) p →ₗ[k] V m :=
    b t m p ∘ₗ (H.map (e t m).hom p).hom
  have hbij : ∀ t m p, Function.Bijective (H.map (e t m).hom p).hom := fun t m p =>
    (((GradedObject.eval p).mapIso (H.mapIso (e t m))).toLinearEquiv).bijective
  -- the maps of the generators in common spaces
  have key : ∀ {t t' m m'} {f : Φ.obj (powers k t m) ⟶ Φ.obj (powers k t' m')}
      {f' : towerObj k 0 (M.colourTower t m ν) (hM t m) ⟶
        towerObj k 0 (M.colourTower t' m' ν) (hM t' m')} {c : k},
      f ≫ (e t' m').hom = c • ((e t m).hom ≫ f') → ∀ (U : V m →ₗ[k] V m') (y : k) (p),
        (∀ v, b t' m' p (H.map f' p v) = y • U (b t m p v)) →
          ∀ v, b' t' m' p (H.map f p v) = (c * y) • U (b' t m p v) := by
    intro t t' m m' f f' c h U y p hU v
    have h' : H.map f ≫ H.map (e t' m').hom = c • (H.map (e t m).hom ≫ H.map f') := by
      rw [← H.map_comp, h, H.map_smul, H.map_comp]
    have h'' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun h' p)) v
    refine (congrArg (b t' m' p) h'').trans ((map_smul (b t' m' p) c _).trans ?_)
    rw [mul_smul]
    exact congrArg (c • ·) (hU _)
  refine KirbyColour.nonempty_iso_of_embeddings (Φ' := Φ') (b := b') ha
    (fun t m p => (hb t m p).comp (hbij t m p).1) (fun t m p => ?_) (fun t m i j hj => ?_)
    (fun t m i j hj => ?_) fun m i h => ?_
  · exact (hab t m p).trans (LinearMap.range_comp_of_range_eq_top (b t m p)
      (LinearMap.range_eq_top.2 (hbij t m p).2)).symm
  · obtain ⟨f, hf, U, x, y, hU⟩ := hcup t m i j hj
    have h1 : j + DottedTLGen.cup.dom + (m i - j) = m i := by simp [DottedTLGen.dom, hj]
    have h2 : j + DottedTLGen.cup.cod + (m i - j) = addPair m i i := by
      simp only [DottedTLGen.cod, addPair, Pi.add_apply, Pi.single_eq_same]
      omega
    obtain ⟨c, -, hc⟩ := he .cup i j (m i - j) t t m (addPair m i) h1 h2 (sub_self _).symm
      (fun l hl => ⟨rfl, by simp [addPair, hl]⟩) f hf
    rw [← cupAt_eq_genAt t m i j hj h1 h2 (sub_self _).symm fun l hl =>
      ⟨rfl, by simp [addPair, hl]⟩] at hc
    exact ⟨U, x, c * y, fun p => ⟨(hU p).1, key hc U y p (hU p).2⟩⟩
  · obtain ⟨f, hf, U, x, y, hU⟩ := hcap t m i j hj
    have h1 : j + DottedTLGen.cap.dom + (m i - j) = addPair m i i := by
      simp only [DottedTLGen.dom, addPair, Pi.add_apply, Pi.single_eq_same]
      omega
    have h2 : j + DottedTLGen.cap.cod + (m i - j) = m i := by simp [DottedTLGen.cod, hj]
    obtain ⟨c, -, hc⟩ := he .cap i j (m i - j) t t (addPair m i) m h1 h2 (sub_self _).symm
      (fun l hl => ⟨rfl, by simp [addPair, hl]⟩) f hf
    rw [← capAt_eq_genAt t m i j hj h1 h2 (sub_self _).symm fun l hl =>
      ⟨rfl, by simp [addPair, hl]⟩] at hc
    exact ⟨U, x, c * y, fun p => ⟨(hU p).1, key hc U y p (hU p).2⟩⟩
  · obtain ⟨U, x, hU⟩ := hdot m i h
    refine ⟨((δ i m : kˣ) : k) • U, (δ i m)⁻¹ * x, fun t p => ?_⟩
    obtain ⟨f, hf, hU⟩ := hU t
    have h1 : 0 + DottedTLGen.dot.dom + (m i - 1 - 0) = m i := by
      simp only [DottedTLGen.dom]
      omega
    have h2 : DottedTLGen.dot.degree = t i - (t - Pi.single i 2 : Fin r → ℤ) i := by
      simp [DottedTLGen.degree]
    have h3 : ∀ l, l ≠ i → t l = (t - Pi.single i 2 : Fin r → ℤ) l ∧ m l = m l := fun l hl =>
      ⟨by simp [hl], rfl⟩
    obtain ⟨c, hδ, hc⟩ := he .dot i 0 (m i - 1 - 0) t (t - Pi.single i 2) m m h1 h1 h2 h3 f hf
    have h4 : ShiftedDottedTL.genAt i .dot 0 (m i - 1 - 0) h1 h1 h2 h3 =
        KirbyColour.dotAt t m ⟨i, ⟨0, h⟩⟩ :=
      (dotAt_eq_genAt (k := k) t m ⟨i, ⟨0, h⟩⟩ h1 h1 h2 h3).symm
    rw [h4, hδ rfl] at hc
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [(hU p).1, LinearMap.smul_apply, smul_smul, ← Units.val_mul, mul_right_comm,
        inv_mul_cancel, one_mul]
    · refine (key hc U 1 p (fun v => ((hU p).2 v).trans (one_smul _ _).symm) v).trans ?_
      rw [mul_one]
      rfl

end FoamCat

end
