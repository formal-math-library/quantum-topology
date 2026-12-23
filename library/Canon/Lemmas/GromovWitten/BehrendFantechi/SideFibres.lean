/-
The fibres of the vectors at all vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homogeneous
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleIso

/-!
# The fibres of the vectors at all vertices

Let the multiplicative group act on curve bundles at the vertices of a fixed map.  The homogeneous
parts of these bundles are the summands of a torus bundle.  It has the same total space as the
orbibundle of the families of vectors.

## Main definitions

* `GromovWitten.CurveBundle.sidesBundle`: the torus bundle.
* `GromovWitten.CurveBundle.sidesEquiv`: its fibres.
* `GromovWitten.CurveBundle.sidesBundleTotal`: its total space.

## Main results

* `GromovWitten.CurveBundle.exists_toFun_sides`: the charts of the orbibundle on the fibres.
* `GromovWitten.CurveBundle.sidesEquiv_torusAction`: the torus.
* `GromovWitten.CurveBundle.tendsToVector_sidesEquiv_iff`: converging vectors.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- The vectors of an external sum over the centre of a chart. -/
theorem Orbibundle.toFun_pi_zero {N : ℕ} {D r : Fin N → ℕ} {B : Fin N → Type}
    [∀ i, TopologicalSpace (B i)] {chart : ∀ i, B i → OrbifoldChart (D i) (B i)}
    {w : ∀ i, Fin (r i) → ℕ} (E : ∀ i, Orbibundle (chart i) (w i)) (b : ∀ i, B i)
    (y : ∀ i, Fin (r i) → ℂ) : ((pi E).chartAt b).toFun (0, (piCoord r).symm y) =
      fun i => ((E i).chartAt (b i)).toFun (0, y i) := by
  refine funext fun i => congrArg ((E i).chartAt (b i)).toFun (Prod.ext ?_ ?_)
  · exact congrFun (map_zero (piCoord D)) i
  · exact congrFun ((piCoord r).apply_symm_apply y) i

/-- The same for two summands. -/
theorem Orbibundle.toFun_prod_zero {D D' r r' : ℕ} {B B' : Type} [TopologicalSpace B]
    [TopologicalSpace B'] {chart : B → OrbifoldChart D B} {chart' : B' → OrbifoldChart D' B'}
    {w : Fin r → ℕ} {w' : Fin r' → ℕ} (E : Orbibundle chart w) (E' : Orbibundle chart' w')
    (b : B × B') (y : (Fin r → ℂ) × (Fin r' → ℂ)) :
    ((E.prod E').chartAt b).toFun (0, (splitCoord r r').symm y) =
      ((E.chartAt b.1).toFun (0, y.1), (E'.chartAt b.2).toFun (0, y.2)) := by
  have h1 := map_zero (splitCoord D D')
  have h2 := (splitCoord r r').apply_symm_apply y
  exact Prod.ext (congrArg₂ (fun u y => (E.chartAt b.1).toFun (u, y)) (congrArg Prod.fst h1)
    (congrArg Prod.fst h2)) (congrArg₂ (fun u y => (E'.chartAt b.2).toFun (u, y))
      (congrArg Prod.snd h1) (congrArg Prod.snd h2))

namespace CurveBundle

section

variable {g n : ℕ} {C : StableNodalCurve g n} (hg : 2 < 2 * g + n)

/-- The vectors over a curve are those over the centre of its chart. -/
theorem exists_toFun_orbibundle {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, 0 < w i) {b : StableNodalCurve.Moduli g n} (hb : b = .mk C) :
    ∃ L : V.fibre C ≃ₗ[ℂ] (Fin r → ℂ), ∀ x,
      ((V.orbibundle hw hg).chartAt b).toFun (0, L x) = Total.mk x := by
  subst hb
  obtain ⟨-, A, -, hA⟩ := (V.exists_orbibundleChart (curveChart hg (.mk C))).choose_spec 0
    (V.exists_orbibundleChart (curveChart hg (.mk C))).choose.zero_mem
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (((isOrbifoldAtlas_curveAtlas hg).apply_zero (.mk C)).symm.trans
    ((curveChart hg (.mk C)).apply_eq 0 (curveAtlas hg (.mk C)).zero_mem))
  refine ⟨(V.map e he).trans ((V.frame _ _ _).trans A.toLinearEquiv), fun x => (hA _).trans ?_⟩
  refine Total.mk_eq_mk_iff.2 ⟨_, he.symm, ?_⟩
  refine Eq.trans (congrArg (V.map _ he.symm) ?_) (V.map_symm_map he x)
  exact (LinearEquiv.symm_apply_eq _).2 (A.symm_apply_apply _)

/-- The same for the small copy of the moduli space. -/
theorem exists_toFun_small {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w)
    (hw : ∀ i, 0 < w i) : ∃ L : V.fibre C ≃ₗ[ℂ] (Fin (Fintype.card ι) → ℂ), ∀ x,
      ((V.small hw hg).chartAt (toSmallModuli g n (.mk C))).toFun (0, L x) =
        V.smallTotal hw hg (.mk x) := by
  obtain ⟨L, hL⟩ := (V.reindex (Fintype.equivFin ι).symm).exists_toFun_orbibundle (C := C) hg
    (fun _ => hw _) ((toSmallModuli g n).symm_apply_apply (.mk C))
  exact ⟨L, fun x => congrArg ((V.reindex (Fintype.equivFin ι).symm).smallHomeomorph
    (fun _ => hw _) hg) (hL x)⟩

end

variable {a b : ℕ} {g n : Fin a ⊕ Fin b → ℕ} {ι : Fin a ⊕ Fin b → Type} [∀ v, Fintype (ι v)]
  {w : ∀ v, ι v → ℕ} {V : ∀ v, CurveBundle (g v) (n v) (w v)}

/-- The vectors over curves at all vertices are those over the centre of their chart. -/
theorem exists_toFun_sides (hw : ∀ v i, 0 < w v i) (hg : ∀ v, 2 < 2 * g v + n v)
    (C : ∀ v, StableNodalCurve (g v) (n v)) :
    ∃ L : (∀ v, (V v).fibre (C v)) ≃ₗ[ℂ] (Fin ((∑ i, Fintype.card (ι (.inl i))) +
        ∑ i, Fintype.card (ι (.inr i))) → ℂ), ∀ x,
      ((sides V hw hg).chartAt (VertexChart.toSmallSides g n fun v => .mk (C v))).toFun (0, L x) =
        sidesTotal V hw hg fun v => .mk (x v) := by
  choose L hL using fun v => (V v).exists_toFun_small (C := C v) (hg v) (hw v)
  refine ⟨(LinearEquiv.piCongrRight L).trans ((LinearEquiv.sumPiEquivProdPi ℂ _ _ _).trans
    (((piCoord _).symm.toLinearEquiv.prodCongr (piCoord _).symm.toLinearEquiv).trans
      (splitCoord _ _).symm.toLinearEquiv)), fun x => (Orbibundle.toFun_prod_zero ..).trans ?_⟩
  exact Prod.ext ((Orbibundle.toFun_pi_zero ..).trans (funext fun i => hL (.inl i) (x (.inl i))))
    ((Orbibundle.toFun_pi_zero ..).trans (funext fun i => hL (.inr i) (x (.inr i))))

variable {k : ∀ v, ι v → ℤ} (A : ∀ v, (V v).TorusAction (k v))

/-- **The vectors at all vertices as a torus bundle.** -/
def sidesBundle : FixedMaps.TorusBundle g n where
  index := Σ v, range (k v)
  vertex i := i.1
  coord i := {l // k i.1 l = i.2}
  bundle i := (A i.1).homogeneous i.2
  weight i := (i.2 : ℤ)

variable {C C' : ∀ v, StableNodalCurve (g v) (n v)}

variable (C) in
/-- Its vectors are the families of vectors at the vertices. -/
def sidesEquiv : (sidesBundle A).fibre C ≃ₗ[ℂ] ∀ v, (V v).fibre (C v) :=
  (LinearEquiv.piCurry ℂ fun v (j : range (k v)) => ((A v).homogeneous j).fibre (C v)).trans
    (.piCongrRight fun v => (A v).homogeneousEquiv (C v))

theorem sidesEquiv_map {e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier}
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) (x : (sidesBundle A).fibre C) (v : Fin a ⊕ Fin b) :
    sidesEquiv A C' ((sidesBundle A).map e he x) v = (V v).map (e v) (he v) (sidesEquiv A C x v) :=
  (A v).homogeneousEquiv_map (C := C v) (he v) fun j => x ⟨v, j⟩

/-- A family of vectors converges when those at the vertices do. -/
theorem tendsToVector_sidesEquiv_iff {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v l, (C v).carrier → (D l v).carrier} {x : ∀ l, (sidesBundle A).fibre (D l)}
    {x₀ : (sidesBundle A).fibre C} : (sidesBundle A).TendsToVector h x x₀ ↔ ∀ v,
      (V v).TendsToVector (h v) (fun l => sidesEquiv A (D l) (x l) v) (sidesEquiv A C x₀ v) := by
  have key v := TorusAction.tendsToVector_homogeneousEquiv_iff (A := A v) (h := h v)
    (x := fun l j => x l ⟨v, j⟩) (x₀ := fun j => x₀ ⟨v, j⟩)
  exact ⟨fun H v => (key v).2 fun j => H ⟨v, j⟩, fun H i => (key i.1).1 (H i.1) i.2⟩

/-- The scalars act on the summands by their powers. -/
theorem sidesEquiv_zpow (t : ℂˣ) (x : (sidesBundle A).fibre C) (v : Fin a ⊕ Fin b) :
    sidesEquiv A C (fun i => ((t ^ (i.2 : ℤ) : ℂˣ) : ℂ) • x i) v =
      (A v).act (C v) t (sidesEquiv A C x v) :=
  (A v).homogeneousEquiv_smul (C := C v) t fun j => x ⟨v, j⟩

/-- **The torus** acts by the generators of the actions. -/
theorem sidesEquiv_torusAction (x : (sidesBundle A).fibre C) (v : Fin a ⊕ Fin b) :
    sidesEquiv A C ((sidesBundle A).torusAction C x) v =
      (A v).generator (C v) (sidesEquiv A C x v) :=
  ((A v).generator_homogeneousEquiv (C := C v) fun j => x ⟨v, j⟩).symm

/-- **The total space** of the torus bundle: families of vectors at the vertices. -/
def sidesBundleTotal : (sidesBundle A).Total ≃ₜ ∀ v, (V v).Total :=
  have : FirstCountableTopology (sidesBundle A).Total :=
    (sidesBundle A).partsHomeomorph.isInducing.firstCountableTopology
  let f (x : (sidesBundle A).Total) (v : Fin a ⊕ Fin b) : (V v).Total :=
    Quotient.liftOn x (fun x => Total.mk (sidesEquiv A x.1 x.2 v)) fun _ _ ⟨e, he, h⟩ =>
      Total.mk_eq_mk_iff.2 ⟨e v, he v, by rw [← h, sidesEquiv_map]⟩
  have hs {C : ∀ v, StableNodalCurve (g v) (n v)} (s : ∀ v, (V v).fibre (C v)) :
      f (.mk ((sidesEquiv A C).symm s)) = fun v => Total.mk (s v) :=
    congrArg (fun (s : ∀ v, (V v).fibre (C v)) v => Total.mk (s v))
      ((sidesEquiv A C).apply_symm_apply s)
  have hf : Bijective f := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · refine Quotient.inductionOn₂ x y fun x y h => ?_
      choose e he h using fun v => Total.mk_eq_mk_iff.1 (congrFun h v)
      exact Quotient.sound ⟨e, he, (sidesEquiv A y.1).injective
        (funext fun v => (sidesEquiv_map A he x.2 v).trans (h v))⟩
    · choose C s h using fun v => Total.exists_mk (x v)
      exact ⟨.mk ((sidesEquiv A C).symm s), (hs s).trans (funext h)⟩
  { Equiv.ofBijective f hf with
    continuous_toFun := continuous_pi fun v => continuous_iff_seqContinuous.2 fun X X₀ hX => by
      obtain ⟨C, D, h, x, x₀, H, hx, hk, rfl⟩ := FixedMaps.TorusBundle.exists_tendsToVector hX
      exact (((tendsToVector_sidesEquiv_iff A).1 hx v).tendsto_mk (H v)).congr'
        (hk.mono fun k hk => congrArg (f · v) hk)
    continuous_invFun := continuous_iff_seqContinuous.2 fun X X₀ hX => by
      choose C D h x x₀ H hx hk h0 using fun v => exists_tendsToVector (tendsto_pi_nhds.1 hX v)
      have h1 := ((tendsToVector_sidesEquiv_iff A (h := h)
        (x := fun k => (sidesEquiv A fun v => D v k).symm fun v => x v k)
        (x₀ := (sidesEquiv A C).symm x₀)).2 fun v => by
          simpa only [LinearEquiv.apply_symm_apply] using hx v).tendsto_mk H
      have h2 {X : ∀ v, (V v).Total} {C : ∀ v, StableNodalCurve (g v) (n v)}
          {s : ∀ v, (V v).fibre (C v)} (h : ∀ v, Total.mk (s v) = X v) :
          .mk ((sidesEquiv A C).symm s) = (Equiv.ofBijective f hf).symm X :=
        ((Equiv.ofBijective f hf).symm_apply_eq.2 ((hs s).trans (funext h)).symm).symm
      rw [h2 h0] at h1
      exact h1.congr' ((eventually_all.2 hk).mono fun k hk => h2 hk) }

end CurveBundle

end GromovWitten
