import Canon.FurtherTheory.StolzTeichner.Twist

/-!
# Negatives of bilinear maps

The negative of a tensor product, and of a free generator, is again one.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherTheory.ModuleSheaf

variable {S : CSManifold.{u}} {V V' W : ModuleSheaf S}

/-- The negative of a bilinear map. -/
def Bilinear.neg (b : Bilinear V V' W) : Bilinear V V' W where
  app U := -b.app U
  continuous U := (b.continuous U).neg
  natural h x y := (congrArg Neg.neg (b.natural h x y)).trans (map_neg (W.restrict h) _).symm
  app_smul_left U a x y := (congrArg Neg.neg (b.app_smul_left U a x y)).trans (smul_neg _ _).symm
  app_smul_right_even U a x y h :=
    (congrArg Neg.neg (b.app_smul_right_even U a x y h)).trans (smul_neg _ _).symm
  app_smul_right_odd U a x y h :=
    (congrArg Neg.neg (b.app_smul_right_odd U a x y h)).trans (smul_neg _ _).symm
  app_parity U x y := (map_neg (W.parity U) _).trans (congrArg Neg.neg (b.app_parity U x y))

theorem Bilinear.IsTensor.neg {b : Bilinear V V' W} (hb : b.IsTensor) : b.neg.IsTensor := by
  intro W' c
  obtain ⟨L, hL, hu⟩ := hb W' c.neg
  refine ⟨L, fun U x y => ?_, fun L' hL' => hu L' fun U x y => ?_⟩
  · exact (map_neg (L.app U) _).trans ((congrArg Neg.neg (hL U x y)).trans (neg_neg _))
  · exact neg_injective ((map_neg (L'.app U) _).symm.trans ((hL' U x y).trans (neg_neg _).symm))

theorem Bilinear.IsTensorOver.neg {A : ModuleSheaf S} {b : Bilinear V V' W} {r : Bilinear V A V}
    {l : Bilinear A V' V'} (hb : b.IsTensorOver r l) : b.neg.IsTensorOver r.neg l.neg := by
  have h {W' : ModuleSheaf S} (c : Bilinear V V' W') (U x a y) :
      c.app U (r.neg.app U x a) y = c.app U x (l.neg.app U a y) ↔
        c.app U (r.app U x a) y = c.app U x (l.app U a y) := by
    rw [show r.neg.app U x a = -r.app U x a from rfl, show l.neg.app U a y = -l.app U a y from rfl,
      LinearMap.map_neg₂, map_neg, neg_inj]
  refine ⟨fun U x a y => (h b.neg U x a y).2 (congrArg Neg.neg (hb.1 U x a y)), fun W' c hc => ?_⟩
  obtain ⟨L, hL, hu⟩ := hb.2 W' c.neg fun U x a y => congrArg Neg.neg ((h c U x a y).1 (hc U x a y))
  refine ⟨L, fun U x y => ?_, fun L' hL' => hu L' fun U x y => ?_⟩
  · exact (map_neg (L.app U) _).trans ((congrArg Neg.neg (hL U x y)).trans (neg_neg _))
  · exact neg_injective ((map_neg (L'.app U) _).symm.trans ((hL' U x y).trans (neg_neg _).symm))

theorem IsFreeOn.neg {v : V.sections ⊤} (hv : V.IsFreeOn v) : V.IsFreeOn (-v) := fun U => by
  let := S.functionsTopology U
  have e : (fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) (-v)) =
      Neg.neg ∘ fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) v := funext fun a => by
    rw [Function.comp_apply, map_neg, smul_neg]
  rw [e]
  exact (Homeomorph.neg (V.sections U)).isHomeomorph.comp (hv U)

end FurtherTheory.ModuleSheaf

end
