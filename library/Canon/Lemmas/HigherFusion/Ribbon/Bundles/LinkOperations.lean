import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Links
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Operators

/-!
# Operators on constructible bundles keep the condition on the link maps

If the link maps of a family of constructible bundles are constructible bundles, so are those of its
restrictions along maps of the parameters and along operators of the simplex.

## Main results

* `HigherFusion.ConstructibleBundle.HasConstructibleLinks.pull`
* `HigherFusion.ConstructibleBundle.HasConstructibleLinks.reindex`
-/

open Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth isSmooth_fst isSmooth_snd)
open Region (face lower unzipMap unzipMap_mem_face lower_unzipMap)

variable {P Q Q' : ParameterSpace} {m n : ℕ}

/-- Fibre bundles pull back along smooth maps of the parameters to all families with the same
fibres. -/
theorem FramedFamily.IsFibreBundle.pullOn {V : FramedFamily Q} {B : Set Q.Point} {B' : Set Q'.Point}
    (h : V.IsFibreBundle B) {g : Q'.Point → Q.Point} (hg : IsSmooth g) (hB : MapsTo g B' B)
    {S T : Set (Q'.Points V.dim)} {A : Q'.Points V.dim → Matrix (Fin 3) (Fin V.dim) ℝ}
    (hS : ∀ w, w.2 ∈ B' → (w ∈ S ↔ (w.1, g w.2) ∈ V.space))
    (hT : ∀ w, w.2 ∈ B' → (w ∈ T ↔ (w.1, g w.2) ∈ V.wall)) :
    FramedFamily.IsFibreBundle ⟨V.dim, S, T, A⟩ B' := by
  intro b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, hτ', hσ'⟩ := h (g b) (hB hb)
  refine ⟨g ⁻¹' O, hg.continuous.continuousAt.preimage_mem_nhds hO, fun x => τ (x.1, g x.2),
    fun x => σ (x.1, g x.2), (hτ.pull hg).mono fun w hw => ?_, (hσ.pull hg).mono fun w hw => ?_,
    fun w hw hwO => ?_, fun w hw hwO => ?_⟩
  · exact ⟨(hS w hw.2.2).1 hw.1, hw.2.1, hB hw.2.2⟩
  · exact ⟨(hS _ hb).1 hw.1, hw.2.1, hB hw.2.2⟩
  · have h := hτ' _ ((hS w hwO.2).1 hw) ⟨hwO.1, hB hwO.2⟩
    exact ⟨(hS _ hb).2 h.1, h.2.1, (hT _ hb).trans (h.2.2.trans (hT w hwO.2).symm)⟩
  · have h := hσ' (w.1, g w.2) ((hS _ hb).1 hw) ⟨hwO.1, hB hwO.2⟩
    exact ⟨(hS (σ (w.1, g w.2), w.2) hwO.2).2 h.1, h.2⟩

namespace ConstructibleBundle.HasConstructibleLinks

/-- The condition on the link maps is natural in the parameters. -/
theorem pull {X : ConstructibleBundle Q n} (h : X.HasConstructibleLinks) {g : P.Point → Q.Point}
    (hg : IsSmooth g) : (X.pull g hg).HasConstructibleLinks := by
  intro i j hij p Z
  have hG : IsSmooth (P := (cube (X.unzip i).dim).prod (P.prod (cube j)))
      (Q := (cube (X.unzip i).dim).prod (Q.prod (cube j))) (Prod.map id (Prod.map g id)) :=
    (isSmooth_fst (Q := P.prod (cube j))).prodMk ((isSmooth_pullParam hg j).comp isSmooth_snd)
  exact ⟨(h i j hij (g p) Z).1.pullOn hG (fun z hz => ⟨hz.1, congrArg g hz.2.1, hz.2.2⟩)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl, (h i j hij (g p) Z).2.pullOn hG
      (fun z hz => ⟨hz.1, congrArg g hz.2.1, hz.2.2⟩) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl⟩

/-- The condition on the link maps is natural in the simplex. -/
theorem reindex {X : ConstructibleBundle P n} (h : X.HasConstructibleLinks)
    (θ : Fin (m + 1) →o Fin (n + 1)) : (X.reindex θ).HasConstructibleLinks := by
  intro i j hij p Z
  let Z' : Set (Fin (θ j)) := {k | ∃ l ∈ Z, (θ ⟨l, l.2.trans j.2⟩ : ℕ) = k}
  have hG : IsSmooth (P := (cube (X.unzip (θ i)).dim).prod (P.prod (cube j)))
      (Q := (cube (X.unzip (θ i)).dim).prod (P.prod (cube (θ j))))
      (Prod.map id (Prod.map id (unzipMap θ j))) :=
    (isSmooth_fst (Q := P.prod (cube j))).prodMk ((isSmooth_unzipParam θ j).comp isSmooth_snd)
  have hZ (b : (P.prod (cube j)).Point) (hb : b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z) :
      b.1 = p ∧ unzipMap θ j b.2 ∈ face (θ i) (θ j) ∧ ∀ k, unzipMap θ j b.2 k = 0 ↔ k ∈ Z' := by
    refine ⟨hb.1, unzipMap_mem_face θ hij hb.2.1, fun k => ?_⟩
    simp only [unzipMap, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    refine exists_congr fun l => ?_
    split_ifs with hl
    exacts [(hb.2.2 l).trans (and_iff_left hl).symm, by simp [hl]]
  have hL {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w.2.2 ∈ face i j)
      (hs : (w.1, w.2.1, unzipMap θ j w.2.2) ∈ (X.unzip (θ j)).space) :=
    (X.reindex_of_mem θ hij (w := w) ⟨hs, hw⟩).1
  have hS {T : Set ((P.prod (cube (θ j))).Points (X.unzip (θ j)).dim)}
      (hT : T ⊆ (X.unzip (θ j)).space) (y : Fin (X.unzip (θ i)).dim → ℝ)
      {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w.2.2 ∈ face i j) :
      ((w.1, w.2.1, unzipMap θ j w.2.2) ∈ T ∧ w.2 ∈ overCube P j) ∧
          (X.reindex θ).link i j hij w = y ↔
        (w.1, w.2.1, unzipMap θ j w.2.2) ∈ T ∧
          X.link (θ i) (θ j) (θ.monotone hij) (w.1, w.2.1, unzipMap θ j w.2.2) = y :=
    ⟨fun h => ⟨h.1.1, (hL hw (hT h.1.1)).symm.trans h.2⟩,
      fun h => ⟨⟨h.1, hw.1⟩, (hL hw (hT h.1)).trans h.2⟩⟩
  have hs := (X.isManifold (θ j)).subset
  have hl (T : Set ((P.prod (cube (θ i))).Points (X.unzip (θ i)).dim))
      (z : (P.prod (cube j)).Points (X.unzip (θ i)).dim) :=
    iff_of_eq (congrArg (fun u => (z.1, z.2.1, u) ∈ T) (lower_unzipMap θ hij z.2.2))
  exact ⟨(h (θ i) (θ j) (θ.monotone hij) p Z').1.pullOn hG
      (fun z hz => ⟨(hl _ z).2 hz.1.1, hZ _ hz.2⟩) (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1)
        fun w hw => hS hs w.2.1 hw.2.2.1,
    (h (θ i) (θ j) (θ.monotone hij) p Z').2.pullOn hG
      (fun z hz => ⟨⟨(hl _ z).2 hz.1.1.1, fun hw => hz.1.2 ⟨(hl _ z).1 hw, hz.1.1.2⟩⟩, hZ _ hz.2⟩)
        (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1) fun w hw => hS hs w.2.1 hw.2.2.1⟩

end ConstructibleBundle.HasConstructibleLinks

end HigherFusion

end
