/-
Maps with a section whose fibres are trivial in the fundamental groupoid.
-/
import Canon.Lemmas.FundamentalGroup.LocalNaturality
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.PathConnected

/-!
# Maps with a section and trivial fibres

Let `p : X → P` be a map with a section `s`, such that every point is joined to the section
inside its fibre, two paths inside one fibre with common ends are homotopic in `X`, and near
each point the paths are pushed to the section along paths inside fibres.  Then `p` is bijective
on fundamental groups at every base point, and `X` is path connected when `P` is.

## Main results

* `FundamentalGroup.bijective_map_of_fibrewise`
* `pathConnectedSpace_of_fibrewise`
-/

open CategoryTheory Topology

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {p : C(X, P)} {s : C(P, X)}

/-- A space with a map to a path connected space that has a section, in which every point is
joined to the section, is path connected. -/
theorem pathConnectedSpace_of_fibrewise [PathConnectedSpace P]
    (hη : ∀ x, Nonempty (Path x (s (p x)))) : PathConnectedSpace X :=
  ⟨(PathConnectedSpace.nonempty (X := P)).map s, fun x y => (hη x).elim fun a => (hη y).elim
    fun b => ⟨a.trans (((PathConnectedSpace.somePath (p x) (p y)).map s.continuous).trans b.symm)⟩⟩

namespace FundamentalGroup

/-- A map with a section, with fibres that are trivial in the fundamental groupoid, is bijective
on fundamental groups, if near each point the paths are pushed to the section inside fibres. -/
theorem bijective_map_of_fibrewise (hps : ∀ w, p (s w) = w)
    (hη : ∀ x, ∃ a : Path x (s (p x)), ∀ t, p (a t) = p x)
    (hfib : ∀ {x y : X} (a b : Path x y), (∀ t, p (a t) = p x) → (∀ t, p (b t) = p x) →
      a.Homotopic b)
    (hloc : ∀ x, ∃ W ∈ 𝓝 x, ∀ {y z : X} (γ : Path y z), (∀ t, γ t ∈ W) →
      ∃ (a : Path y (s (p y))) (b : Path z (s (p z))), (∀ t, p (a t) = p y) ∧
        (∀ t, p (b t) = p z) ∧
        (γ.trans b).Homotopic (a.trans (γ.map (s.comp p).continuous)))
    (x : X) : Function.Bijective (FundamentalGroup.map p x) := by
  choose η hη using hη
  have nat : ∀ {y z : X} (c : Path.Homotopic.Quotient y z),
      c.trans (.mk (η z)) = (Path.Homotopic.Quotient.mk (η y)).trans (c.map (s.comp p)) :=
    fun {y z} c => FundamentalGroupoid.naturality_of_local (𝟭 _)
      (FundamentalGroupoid.map (s.comp p)) (fun w => Path.Homotopic.Quotient.mk (η w))
      (fun w => by
        obtain ⟨W, hW, h⟩ := hloc w
        refine ⟨W, hW, fun {y z} γ hγ => ?_⟩
        obtain ⟨a, b, ha, hb, hab⟩ := h γ hγ
        change (Path.Homotopic.Quotient.mk γ).trans (.mk (η z)) =
          (Path.Homotopic.Quotient.mk (η y)).trans (.mk (γ.map (s.comp p).continuous))
        rw [Path.Homotopic.Quotient.eq.2 (hfib (η z) b (hη z) hb),
          Path.Homotopic.Quotient.eq.2 (hfib (η y) a (hη y) ha)]
        exact Path.Homotopic.Quotient.eq.2 hab)
      (p := ⟨y⟩) (q := ⟨z⟩) c
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, fun l => ?_⟩
  · have h1 : Path.Homotopic.Quotient.map g (s.comp p) = Path.Homotopic.Quotient.refl _ := by
      rw [Path.Homotopic.Quotient.map_comp,
        show Path.Homotopic.Quotient.map g p = Path.Homotopic.Quotient.refl _ from hg]
      rfl
    have h2 : Path.Homotopic.Quotient.trans g (.mk (η x)) = .mk (η x) :=
      (nat g).trans ((congrArg _ h1).trans (Path.Homotopic.Quotient.trans_refl _))
    calc (g : Path.Homotopic.Quotient x x)
        = (Path.Homotopic.Quotient.trans g (.mk (η x))).trans
            (Path.Homotopic.Quotient.mk (η x)).symm := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
            Path.Homotopic.Quotient.trans_refl]
      _ = Path.Homotopic.Quotient.refl x := by
          rw [h2, Path.Homotopic.Quotient.trans_symm]
  · obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
    refine ⟨Path.Homotopic.Quotient.mk ((η x).trans ((l.map s.continuous).trans (η x).symm)), ?_⟩
    have he : ((η x).trans ((l.map s.continuous).trans (η x).symm)).map p.continuous =
        (Path.refl (p x)).trans (l.trans (Path.refl (p x))) := by
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.refl_apply,
        Path.symm_apply]
      split_ifs
      exacts [hη x _, hps _, hη x _]
    change Path.Homotopic.Quotient.mk
      (((η x).trans ((l.map s.continuous).trans (η x).symm)).map p.continuous) = _
    rw [he, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]

end FundamentalGroup
