/-
Simple modules over the twisted quantum double are induced from centralizers.
-/
import Canon.Lemmas.Links.TwistedDouble.InducedComponent

/-!
# Simple modules over the twisted quantum double

The module over `D^ω G` induced from a simple `α_g`-projective representation of the centralizer of
`g` is simple (`Published.TwistedDouble.simple_inducedModule`). If `X` is a simple module with a
nonzero component of degree `g`, then this component is a simple projective representation of the
centralizer (`Published.TwistedDouble.simple_stabilizerRep`), and `X` is induced from it
(`Published.TwistedDouble.nonempty_iso_inducedModule`).
-/

universe u

open CategoryTheory FurtherTheory.TwistedDouble groupCohomology RepresentationTheory
  TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

variable {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

section Induced

variable {g : G}
  {V : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)}

/-- The module induced from a simple projective representation is simple. -/
theorem simple_inducedModule [Simple V] : Simple (inducedModule g V hω) := by
  obtain ⟨hV, h⟩ := (simple_projective_iff (X := V)).1 inferInstance
  refine simple_module_iff.2 ⟨?_, fun N hN => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V.V)
    refine ⟨ofValueOne hω v, 0, fun h0 => hv ?_⟩
    rw [← ofValueOne_one (hω := hω) v, h0]
    rfl
  · let ev : inducedModule g V hω →ₗ[k] V.V :=
      (LinearMap.proj 1 : (G → V.V) →ₗ[k] V.V) ∘ₗ (inducedSpace ω g V).subtype
    refine (h (N.map ev) ?_).imp (fun h0 => ?_) fun h1 => ?_
    · rintro c _ ⟨f, hf, rfl⟩
      exact ⟨_, hN g c f hf, op_inducedModule_one c f⟩
    · rw [eq_bot_iff]
      intro f hf
      refine Subtype.ext (funext fun x => ?_)
      have hx : ev ((inducedModule g V hω).op g x f) ∈ N.map ev := ⟨_, hN _ _ f hf, rfl⟩
      rw [h0, Submodule.mem_bot] at hx
      exact (op_inducedModule_self x f).symm.trans hx
    · rw [eq_top_iff]
      intro F _
      rw [← RepObj.sum_proj _ F]
      refine N.sum_mem fun a _ => ?_
      by_cases ha : ∃ x, a = x⁻¹ * g * x
      · obtain ⟨x, rfl⟩ := ha
        obtain ⟨f, hf, hfx⟩ : (((theta ω g x x⁻¹)⁻¹ : kˣ) : k) • F.1 x ∈ N.map ev :=
          h1 ▸ Submodule.mem_top
        rw [show (inducedModule g V hω).proj (x⁻¹ * g * x) F =
            (inducedModule g V hω).op (x⁻¹ * g * x) x⁻¹ f from
          ext_of_proj (x := x) (by rw [RepObj.proj_proj, if_pos rfl]) (RepObj.proj_op _ _ _ _) (by
            rw [proj_inducedModule_apply, if_pos (by group), op_inv_inducedModule,
              show f.1 1 = _ from hfx, smul_smul, Units.mul_inv, one_smul])]
        exact hN _ _ f hf
      · rw [show (inducedModule g V hω).proj a F = 0 from Subtype.ext (funext fun x => by
          rw [proj_inducedModule_apply, if_neg fun e => ha ⟨x, by rw [e]; group⟩]
          rfl)]
        exact N.zero_mem

end Induced

/-- A nonzero component of a simple module is a simple projective representation of the
centralizer. -/
theorem simple_stabilizerRep (X : RepObj ω hω) [Simple X] {g : G} (hg : component X g ≠ ⊥) :
    Simple (stabilizerRep X g) := by
  refine simple_projective_iff.2 ⟨Submodule.nontrivial_iff_ne_bot.2 hg, fun N hN => ?_⟩
  let ι : (stabilizerRep X g).V →ₗ[k] X := (component X g).subtype
  have hι (v : (stabilizerRep X g).V) : X.proj g (ι v) = ι v := mem_component.1 (Subtype.prop _)
  have hinj : Function.Injective ι := Subtype.val_injective
  let W : Submodule k X := ⨅ x, (N.map ι).comap (X.op g x)
  have hW {v : X} : v ∈ W ↔ ∀ x, X.op g x v ∈ N.map ι := by
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap]
  have h := ((simple_module_iff (X := X)).1 inferInstance).2 W fun h y v hv => hW.2 fun x => by
    rw [RepObj.op_op]
    split_ifs
    · exact Submodule.smul_mem _ _ (hW.1 hv (x * y))
    · exact Submodule.zero_mem _
  refine h.imp (fun h0 => ?_) fun h1 => ?_
  · rw [eq_bot_iff]
    intro v hv
    have : ι v ∈ W := hW.2 fun x => by
      by_cases hx : g = x * g * x⁻¹
      · exact ⟨_, hN ⟨x, Subgroup.mem_centralizer_singleton_iff.2
          (mul_inv_eq_iff_eq_mul.1 hx.symm)⟩ v hv, rfl⟩
      · rw [RepObj.op_eq_zero (hι v) hx]
        exact Submodule.zero_mem _
    rw [h0, Submodule.mem_bot] at this
    exact hinj (this.trans (map_zero ι).symm)
  · rw [eq_top_iff]
    intro v _
    obtain ⟨w, hw, hwv⟩ := hW.1 (h1 ▸ Submodule.mem_top : ι v ∈ W) 1
    rwa [← hinj (hwv.trans (hι v))]

/-- The components of conjugate degrees of a module vanish together. -/
theorem component_conj_ne_bot {X : RepObj ω hω} {g : G} (x : G) (h : component X g ≠ ⊥) :
    component X (x * g * x⁻¹) ≠ ⊥ := by
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 h
  refine (Submodule.ne_bot_iff _).2 ⟨X.op (x * g * x⁻¹) x v, ⟨_, X.proj_op _ _ _⟩, fun hx => h0 ?_⟩
  have := X.op_op g x⁻¹ (x * g * x⁻¹) x v
  rw [if_pos (by group), hx, map_zero, inv_mul_cancel] at this
  exact (mem_component.1 hv).symm.trans ((smul_eq_zero.1 this.symm).resolve_left (Units.ne_zero _))

/-- A nonzero module has a nonzero component. -/
theorem exists_component_ne_bot (X : RepObj ω hω) [Nontrivial X] : ∃ g, component X g ≠ ⊥ := by
  by_contra! h
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine hv ?_
  rw [← X.sum_proj v]
  refine Finset.sum_eq_zero fun g _ => ?_
  have : X.proj g v ∈ component X g := ⟨v, rfl⟩
  rwa [h g, Submodule.mem_bot] at this

/-- The canonical morphism from a module `X` over `D^ω G` to the module induced from its component of
degree `g`: the value at `x` of the image of `v` is the component of `v` of degree `x⁻¹ g x`, moved to
the degree `g` by `x`. -/
def toInduced (X : RepObj ω hω) (g : G) : X ⟶ inducedModule g (stabilizerRep X g) hω where
  val :=
    { toFun := fun v => ⟨fun x => (⟨X.op g x v, ⟨_, X.proj_op _ _ _⟩⟩ : component X g), fun c x => by
        refine Subtype.ext ((X.op_op g c g x v).trans ?_)
        rw [if_pos (conj_eq c).symm]
        rfl⟩
      map_add' := fun v w => Subtype.ext (funext fun x => Subtype.ext (map_add (X.op g x) v w))
      map_smul' := fun a v => Subtype.ext (funext fun x => Subtype.ext (map_smul (X.op g x) a v)) }
  property := RepObj.mem_intertwiners fun h y v => Subtype.ext (funext fun x => by
    rw [op_inducedModule_apply]
    refine Subtype.ext ((X.op_op g x h y v).trans ?_)
    split_ifs <;> rfl)

/-- A simple module over `D^ω G` with a nonzero component of degree `g` is induced from this
component. -/
theorem nonempty_iso_inducedModule (X : RepObj ω hω) [Simple X] {g : G} (hg : component X g ≠ ⊥) :
    Nonempty (X ≅ inducedModule g (stabilizerRep X g) hω) := by
  have := simple_stabilizerRep X hg
  have := simple_inducedModule (V := stabilizerRep X g) (hω := hω)
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 hg
  have h : toInduced X g ≠ 0 := fun h => h0 ((mem_component.1 hv).symm.trans (congrArg Subtype.val
    (congrFun (congrArg Subtype.val (LinearMap.congr_fun (congrArg Subtype.val h) v)) 1)))
  have := isIso_of_ne_zero h
  exact ⟨asIso (toInduced X g)⟩

end Published.TwistedDouble
