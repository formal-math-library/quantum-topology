/-
Continuous families of maps of the fibres of two curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.CurveBundle.Stabilizer

/-!
# Maps of the fibres

Maps of the fibres of two curve bundles that respect the isomorphisms of curves and are continuous
in frames give a continuous map of the total spaces.  They can be extended by the identity of a
further summand.

## Main definitions

* `GromovWitten.CurveBundle.FibreMap`: the families of maps.
* `GromovWitten.CurveBundle.FibreMap.total`: the map of the total spaces.
* `GromovWitten.CurveBundle.FibreMap.onFst`, `GromovWitten.CurveBundle.FibreMap.sumId`: the
  extension by zero and by the identity.
-/

open Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι ι' κ : Type} {w : ι → ℕ} {w' : ι' → ℕ} {u : κ → ℕ}

/-- A **continuous family of maps of the fibres** of two curve bundles, which respects the
isomorphisms of curves. -/
structure FibreMap (V : CurveBundle g n w) (V' : CurveBundle g n w') where
  /-- The maps of the fibres. -/
  toFun : ∀ C, V.fibre C → V'.fibre C
  map_toFun : ∀ (C C' : StableNodalCurve g n)
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e) (v : V.fibre C),
    toFun C' (V.map e he v) = V'.map e he (toFun C v)
  continuousOn_toFun : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN),
    ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (toFun _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ)

namespace FibreMap

variable {V : CurveBundle g n w} {V' : CurveBundle g n w'} (f : FibreMap V V')
  (hg : 2 < 2 * g + n)

/-- The map of the total spaces. -/
def total [Finite ι] : C(V.Total, V'.Total) where
  toFun := Total.map f.toFun f.map_toFun
  continuous_toFun := Total.continuous_map_of_frames hg f.continuousOn_toFun

@[simp]
theorem total_mk [Finite ι] {C : StableNodalCurve g n} (v : V.fibre C) :
    f.total hg (.mk v) = .mk (f.toFun C v) :=
  rfl

@[simp]
theorem proj_total [Finite ι] (x : V.Total) : (f.total hg x).proj = x.proj :=
  Total.proj_map (hf := f.map_toFun) x

variable (V V') in
/-- The vectors of the first summand. -/
def inl : FibreMap V (V.sum V') where
  toFun _ v := (v, 0)
  map_toFun _ _ e he _ := Prod.ext rfl (map_zero (V'.map e he)).symm
  continuousOn_toFun F hN := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | i
    · exact (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
        q.2 i).continuousOn.congr fun q _ => congrFun ((V.frame F hN q.1).apply_symm_apply q.2) i
    · exact continuousOn_const.congr fun q _ => congrFun (map_zero (V'.frame F hN q.1)) i

/-- They have the same automorphisms. -/
theorem stabilizerCard_inl [Finite ι] (x : V.Total) :
    ((inl V V').total hg x).stabilizerCard = x.stabilizerCard := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => exists_congr fun he =>
    Prod.ext_iff.trans (and_iff_left (map_zero (V'.map e he))))

/-- Continuity in the same coordinates. -/
theorem continuousOn_of_refl {f : ∀ C, V.fibre C → V'.fibre C} {C : StableNodalCurve g n}
    (F : CoverDiscs C) (hN)
    (h : ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (f _ (((V.reindex (.refl ι)).frame F hN q.1).symm q.2)))
        (((V.reindex (.refl ι)).base F hN ∩ V'.base F hN) ×ˢ univ)) :
    ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (ι → ℂ) =>
      V'.frame F hN q.1 (f _ ((V.frame F hN q.1).symm q.2)))
        ((V.base F hN ∩ V'.base F hN) ×ˢ univ) :=
  h

/-- The maps on the first summand alone. -/
def onFst (W : CurveBundle g n u) : FibreMap (V.sum W) V' where
  toFun C x := f.toFun C x.1
  map_toFun C C' e he x := f.map_toFun C C' e he x.1
  continuousOn_toFun F hN := (f.continuousOn_toFun F hN).comp
    (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι ⊕ κ → ℂ) =>
      (q.1, fun j => q.2 (.inl j))).continuousOn fun q hq =>
        ⟨⟨⟨hq.1.1.1.1, hq.1.1.2⟩, hq.1.2⟩, mem_univ _⟩

/-- The maps on the first summand, together with the identity of the second one. -/
def sumId (W : CurveBundle g n u) : FibreMap (V.sum W) (V'.sum W) where
  toFun C x := (f.toFun C x.1, x.2)
  map_toFun C C' e he x := Prod.ext (f.map_toFun C C' e he x.1) rfl
  continuousOn_toFun F hN := by
    refine continuousOn_pi.2 fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp_continuousOn ((f.continuousOn_toFun F hN).comp
        (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι ⊕ κ → ℂ) =>
          (q.1, fun j => q.2 (.inl j))).continuousOn fun q hq =>
            ⟨⟨⟨hq.1.1.1.1, hq.1.1.2⟩, hq.1.2.1.1, hq.1.1.2⟩, mem_univ _⟩)
    · exact (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × (ι ⊕ κ → ℂ) =>
        q.2 (.inr i)).continuousOn.congr fun q _ =>
          congrFun ((W.frame F hN q.1).apply_symm_apply _) i

end FibreMap

end GromovWitten.CurveBundle
