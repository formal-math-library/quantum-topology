import Canon.Lemmas.HigherFusion.Ribbon.Bundles.ConstantFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Transport
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibres

/-!
# Constructible bundles with given fibres are bundles in products

A constructible bundle over the simplex whose fibres over the vertices are isomorphic to given
families is isomorphic to one whose unzips are open parts of the products of these families with the
cubes.  Over the vertices this isomorphism consists of the given ones.

## Main results

* `HigherFusion.FramedFamily.exists_iso_part`: one unzip.
* `HigherFusion.ConstructibleBundle.exists_fibredBundle`: the bundle.
-/

open CategoryTheory Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth isSmooth_fst)

variable {P : ParameterSpace} {n : ℕ}

namespace FramedFamily

variable {j : ℕ} {W : FramedFamily (P.prod (cube j))}

/-- What an isomorphism of a family over the cube with a part of the product does over the vertex of
the cube, where this part is the whole fibre. -/
def Iso.atVertex {S : Set ((P.prod (cube j)).Points W.dim)}
    (Ψ : W.Iso ((W.pull fun b : (P.prod (cube j)).Point => (b.1, 1)).inter S) (overCube P j))
    (hW : W.wall ⊆ W.space) (hS : ∀ x : P.Points W.dim, (x.1, x.2, 1) ∈ S) :
    (W.pull fun p : P.Point => (p, 1)).Iso (W.pull fun p => (p, 1)) univ :=
  have hq : IsSmooth (P := P) (Q := P.prod (cube j)) fun p => (p, 1) :=
    P.contDiff_vec_retract.prodMk contDiff_const
  have e : ((W.pull fun b : (P.prod (cube j)).Point => (b.1, 1)).inter S).pull
      (fun p : P.Point => (p, 1)) = W.pull fun p => (p, 1) := inter_pull _ hS
  have hC : (fun p : P.Point => ((p, 1) : (P.prod (cube j)).Point)) ⁻¹' overCube P j = univ :=
    eq_univ_of_forall fun _ _ => ⟨zero_le_one, le_rfl⟩
  { hom := fun x => Ψ.hom (x.1, x.2, 1)
    homFrame := fun x => Ψ.homFrame (x.1, x.2, 1)
    inv := fun x => Ψ.inv (x.1, x.2, 1)
    invFrame := fun x => Ψ.invFrame (x.1, x.2, 1)
    isFramedMap_hom := by
      have h := Ψ.isFramedMap_hom.pull (σ := id) hq (q' := fun p => (p, 1)) (fun _ _ => rfl) hW
      rw [hC] at h
      exact h.congr rfl e rfl rfl
    isFramedMap_inv := by
      have h := Ψ.isFramedMap_inv.pull (σ := id) hq (q' := fun p => (p, 1)) (fun _ _ => rfl)
        fun _ h => ⟨hW h.1, h.2⟩
      rw [hC] at h
      exact h.congr e rfl rfl rfl
    hom_inv := fun x hx _ => Ψ.hom_inv _ hx fun _ => ⟨zero_le_one, le_rfl⟩
    inv_hom := fun x hx _ => Ψ.inv_hom _ ⟨hx, hS x⟩ fun _ => ⟨zero_le_one, le_rfl⟩ }

/-- A family of framed manifolds with walls over the cube that is a fibre bundle over the stratum is
an open part of the product of the cube with a family isomorphic to its fibre over the vertex.  Over
the vertex the isomorphism is the given one. -/
theorem exists_iso_part [FiniteDimensional ℝ P.Vec] (hW : W.IsManifold (overCube P j))
    (hB : W.IsFibreBundle (overStratum P j)) {V : FramedFamily P} (hV : V.wall ⊆ V.space)
    (e : V.Iso (W.pull fun p => (p, 1)) univ) :
    ∃ (U : Set ((P.prod (cube j)).Points V.dim)) (Φ : W.Iso (V.part U) (overCube P j)),
      (∃ O, IsOpen O ∧ U = O ∩ V.cubeSpace j) ∧
        (∀ x : (P.prod (cube j)).Points V.dim, (x.1, x.2.1) ∈ V.space → x.2 ∈ overStratum P j →
          x ∈ U) ∧ ∀ x ∈ V.space, Φ.inv (x.1, x.2, 1) = e.hom x ∧
            ∀ t, Φ.invFrame (x.1, x.2, 1) t = e.homFrame x t := by
  obtain ⟨O, hO, hO', ⟨Ψ⟩⟩ := W.exists_iso_product hW hB
  have hS : ∀ x : P.Points W.dim, ((x.1, x.2, 1) : (P.prod (cube j)).Points W.dim) ∈
      O ∩ {x | x.2 ∈ overCube P j} := fun x =>
    ⟨hO' _ fun _ => ⟨zero_lt_one, le_rfl⟩, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  let a := Ψ.atVertex hW.subset hS
  have hW' : (W.pull fun p : P.Point => (p, 1)).wall ⊆ (W.pull fun p : P.Point => (p, 1)).space :=
    fun _ h => hW.subset h
  let f := e.trans a hV hW'
  let f' := f.symm.pull (isSmooth_fst (Q := cube j)) hW' hV
  let U : Set ((P.prod (cube j)).Points V.dim) :=
    {x | (f'.inv x, x.2) ∈ O ∧ x ∈ V.cubeSpace j}
  have hO'' : ∀ w ∈ O ∩ {x | x.2 ∈ overCube P j}, ∀ᶠ z in 𝓝 w,
      z ∈ O ∩ {x | x.2 ∈ overCube P j} ↔ z.2 ∈ overCube P j := fun w hw => by
    filter_upwards [hO.mem_nhds hw.1] with z hz
    exact and_iff_right hz
  let g := f'.inter (S' := U) (fun w hw => (hO'' w hw.2).filter_mono nhdsWithin_le_nhds)
    (fun w hw => and_congr_right fun _ => and_iff_right hw) (fun _ h => hW.subset h)
      fun _ h => hV h
  let g' := g.mono (D := overCube P j) (subset_univ _) (fun _ h => ⟨hW.subset h.1, h.2⟩)
    fun _ h => ⟨hV h.1, h.2⟩
  refine ⟨U, Ψ.trans g' hW.subset fun _ h => ⟨hV h.1, h.2⟩, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨O', hO', h⟩ := continuousOn_iff'.1 (f'.isFramedMap_inv.continuousOn_map.prodMk
      continuous_snd.continuousOn) O hO
    exact ⟨O', hO', Set.ext fun x => ⟨fun hx => ⟨(h.le ⟨hx.1, hx.2.1, mem_univ _⟩).1, hx.2⟩,
      fun hx => ⟨(h.ge ⟨hx.1, hx.2.1, mem_univ _⟩).1, hx.2⟩⟩⟩
  · exact fun x hx hu => ⟨hO' _ hu, hx, fun k => Ioc_subset_Icc_self (hu k)⟩
  · have hu : ((x.1, x.2, 1) : (P.prod (cube j)).Points V.dim) ∈ U :=
      ⟨hO' _ fun _ => ⟨zero_lt_one, le_rfl⟩, hx, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    have h₁ := Iso.transHom_eq e a hx (mem_univ _)
    have h₂ : ((x.1, x.2, 1) : (P.prod (cube j)).Points V.dim) ∈
        {w ∈ (V.part U).space | w.2 ∈ overCube P j} := ⟨⟨hx, hu⟩, hu.2.2⟩
    have h₃ := Iso.transHom_eq g'.symm Ψ.symm h₂.1 h₂.2
    have h₄ : g'.inv (x.1, x.2, 1) = Ψ.hom (e.hom x, x.2, 1) :=
      (indicator_of_mem h₂ _).trans ((indicator_of_mem hu _).trans h₁.1)
    have h₅ : ∀ t, g'.invFrame (x.1, x.2, 1) t =
        Ψ.homFrame (e.hom x, x.2, 1) t * e.homFrame x t := fun t =>
      (congrFun ((indicator_of_mem h₂ _).trans (indicator_of_mem hu _)) t).trans (h₁.2 t)
    have h₆ := Ψ.hom_inv (e.hom x, x.2, 1) (e.isFramedMap_hom.mapsTo x hx (mem_univ _))
      fun _ => ⟨zero_le_one, le_rfl⟩
    refine ⟨h₃.1.trans ((congrArg (fun y => Ψ.inv (y, x.2, 1)) h₄).trans h₆.1), fun t => ?_⟩
    refine (h₃.2 t).trans ((congrArg₂ (fun y A => Ψ.invFrame (y, x.2, 1) t * A) h₄ (h₅ t)).trans ?_)
    rw [← mul_assoc, h₆.2, one_mul]

end FramedFamily

/-- **A constructible bundle whose fibres over the vertices are isomorphic to given families** is
isomorphic to a bundle in the products of these families with the cubes.  Over the vertices the
isomorphism is the given one. -/
theorem ConstructibleBundle.exists_fibredBundle [FiniteDimensional ℝ P.Vec]
    (X : ConstructibleBundle P n) {D : Fin (n + 1) → FramedFamily P}
    (hD : ∀ j, (D j).IsManifold univ) (hD' : ∀ j, (D j).IsFibreBundle univ)
    (e : ∀ j, (D j).Iso (X.fibre j) univ) :
    ∃ (b : FibredBundle D) (Φ : b.toConstructible hD hD' ≅ X), ∀ j, ∀ x ∈ (D j).space,
      Φ.hom.map j (x.1, x.2, 1) = (e j).hom x ∧
        ∀ t, Φ.hom.mapFrame j (x.1, x.2, 1) t = (e j).homFrame x t := by
  choose U Φ hU hU' h using fun j =>
    FramedFamily.exists_iso_part (X.isManifold j) (X.isFibreBundle j) (hD j).subset (e j)
  exact ⟨_, (FibredBundle.transportIso X hD hU hU' Φ hD').symm, h⟩

end HigherFusion

end
