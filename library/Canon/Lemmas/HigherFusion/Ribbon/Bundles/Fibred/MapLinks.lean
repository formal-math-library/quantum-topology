import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Links
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkComposites

/-!
# Extensions by a map to the last stratum whose link maps are constructible bundles

The extension of a constructible bundle by a framed map to its last stratum has composites with this
map as link maps.  They are constructible bundles if the map and the link maps of the bundle are.

## Main results

* `HigherFusion.FibredBundle.IsConstructibleMap.ofMap`
-/

open Set

noncomputable section

namespace HigherFusion.FibredBundle

open Region (face lower_mem_face)

variable {P : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D}
  {E : FramedFamily P}

/-- **The extension by a map to the last stratum** has constructible bundles as link maps if the
bundle and the map have. -/
theorem IsConstructibleMap.ofMap [FiniteDimensional ℝ P.Vec] (hD : ∀ j, (D j).IsManifold univ)
    (hE : E.IsManifold univ) (hb : b.IsLinked) {g : b.LastMap E} (hg : IsConstructibleMap g) :
    (TopStratum.ofMap g).IsLinked := by
  intro i p Z
  by_cases hi : ∀ h : (i : ℕ) < n, ⟨i, h⟩ ∈ {k : Fin n | k.castLE n.le_succ ∈ Z}
  swap
  · have h (s) (hs : s ∈ openFace P i (n + 1) p Z) : False :=
      hi fun h => (hs.2.2 _).1 (hs.2.1.2 (h.trans n.lt_succ_self))
    exact ⟨fun z hz => (h _ hz.2).elim, fun z hz => (h _ hz.2).elim⟩
  have e : overCube P n = {s | s.2 ∈ face n n} :=
    Set.ext fun s => (and_iff_left fun h => absurd h (lt_irrefl n)).symm
  have hf := Eq.subst (motive := fun C => (E.part g.U).IsFramedMap _ id C g.map g.frame) e
    g.isFramedMap
  have H := FramedFamily.IsConstructibleMap.comp_link (h := Nat.lt_succ_iff.1 i.2)
    (h' := le_refl n) (hE.part g.exists_isOpen) (b.isManifold hD (Fin.last n)) (b.isManifold hD i)
    hf (b.isFramedMap i (Fin.last n) (Fin.le_last i)) hi (fun h => absurd h (lt_irrefl n))
    (hg p _) (hb i (Fin.last n) (Fin.le_last i) p _)
  exact H.pullOn TopStratum.isSmooth_before (fun s hs =>
      ⟨hs.1, lower_mem_face n.le_succ hs.2.1, fun k => hs.2.2 (k.castLE n.le_succ)⟩)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    (fun x hx => and_congr_right fun _ => TopStratum.mem_ofMap g hx.2.1)
    (fun x hx => and_congr_right fun _ => TopStratum.mem_ofMap g hx.2.1)
    (fun y hy => ⟨(g.subset hy.2).1, hy.2⟩) fun x hx hx' =>
      (TopStratum.mapLink_of_mem g ((TopStratum.mem_ofMap g hx'.2.1).1 hx.2) hx'.2.1).1

end HigherFusion.FibredBundle

end
