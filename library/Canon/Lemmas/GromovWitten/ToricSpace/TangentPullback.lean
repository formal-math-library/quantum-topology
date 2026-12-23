/-
Isomorphisms of maps to a toric threefold act on the cohomology of the pulled back tangent bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.TensorMap
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles
import Canon.Lemmas.GromovWitten.ToricSpace.TangentAction

/-!
# The pulled back tangent bundle under isomorphisms

Let `f` and `f'` be maps of nodal curves `C` and `C'` to the toric threefold `X` of a triangulation,
and let `H` be an isomorphism of `C` and `C'` that carries `f` to `f'`.  It pulls back the regular
differentials with values in `f'^*T^*X` to those with values in `f^*T^*X`.  If the torus acts on
`C` and `C'` by vector fields that `H` carries to each other, then this respects the torus.

## Main definition

* `GromovWitten.ToricTriangulation.pullTangentForms`: the pull-back of differentials.

## Main result

* `GromovWitten.ToricTriangulation.tangentFormAction_pullTangentForms`: it respects the torus.
-/

open Function Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {n : ℕ} {C C' : NodalCurve n} {f : C.carrier → X.ComplexPoints}
  {f' : C'.carrier → X.ComplexPoints} {H : Biholomorph C.carrier C'.carrier}

/-- The residues at two points that are glued are opposite. -/
theorem exists_opposite_tangentResidues (hf : ∀ k, f (C.node k).1 = f (C.node k).2)
    {θ : Fin X.numTriangles → Fin 3 → atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ tangentForms C.node f)
    {x y : C.carrier} (h : s(x, y) ∈ C.nodePairs) {σ : Fin X.numTriangles}
    (hσ : f x ∈ (chart σ).source) (l : Fin 3) :
    ∃ r, HasSimpleResidue (θ σ l) x r ∧ HasSimpleResidue (θ σ l) y (-r) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
  · subst h1 h2
    exact hθ.2 σ l k hσ
  · subst h1 h2
    obtain ⟨r, h3, h4⟩ := hθ.2 σ l k (hf k ▸ hσ)
    exact ⟨-r, h4, by rwa [neg_neg]⟩

variable (hn : Sym2.map H.toEquiv '' C.nodePairs = C'.nodePairs)
include hn

/-- The branches of the nodes correspond. -/
theorem preimage_branches_of_image_eq :
    H.toEquiv ⁻¹' branches C'.node = branches C.node := by
  ext x
  rw [mem_preimage, FixedMaps.mem_branches_iff, FixedMaps.mem_branches_iff, ← hn, exists_mem_image]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Sym2.mem_map]
  exact ⟨fun ⟨y, hy, h⟩ => H.toEquiv.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

variable (hf' : Continuous f') (hf : ∀ x, f' (H.toEquiv x) = f x)
  (hg : ∀ k, f' (C'.node k).1 = f' (C'.node k).2)

/-- The **pull-back of differentials** with values in the cotangent bundle. -/
def pullTangentForms : tangentForms C'.node f' →ₗ[ℂ] tangentForms C.node f :=
  ((LinearMap.pi fun σ => LinearMap.pi fun i =>
    pullForm H.toEquiv ∘ₗ LinearMap.proj i ∘ₗ LinearMap.proj σ) ∘ₗ
      Submodule.subtype _).codRestrict _ fun θ => by
    obtain rfl : f' ∘ H.toEquiv = f := funext hf
    obtain h | _ := isEmpty_or_nonempty C.carrier
    · refine (congrArg (· ∈ tangentForms C.node _) (funext₂ fun σ i => funext₂ fun e z => ?_)).mpr
        (zero_mem _)
      exact indicator_of_notMem (fun hz => h.elim (e.1.symm z)) _
    have hd := H.mdifferentiable_toFun
    have ho : IsOpenEmbedding H.toEquiv := (biholHomeomorph H).isOpenEmbedding
    have hfin : (branches C'.node).Finite := (finite_range _).union (finite_range _)
    refine ⟨preimage_branches_of_image_eq hn ▸
      pullForm_mem_tangentPoleForms θ.2.1 hfin.isClosed hf' ho hd, fun σ i k hk => ?_⟩
    exact (exists_opposite_tangentResidues hg θ.2 (hn ▸ ⟨_, ⟨k, rfl⟩, rfl⟩ :
      s(H.toEquiv (C.node k).1, H.toEquiv (C.node k).2) ∈ C'.nodePairs) hk i).imp fun r h =>
        ⟨h.1.pullForm ho hd (θ.2.1.1 σ i), h.2.pullForm ho hd (θ.2.1.1 σ i)⟩

theorem coe_pullTangentForms (θ : tangentForms C'.node f') (σ : Fin X.numTriangles) (i : Fin 3) :
    (pullTangentForms hn hf' hf hg θ : Fin X.numTriangles → Fin 3 → atlas ℂ C.carrier → ℂ → ℂ) σ i =
      pullForm H.toEquiv
        ((θ : Fin X.numTriangles → Fin 3 → atlas ℂ C'.carrier → ℂ → ℂ) σ i) :=
  rfl

/-- **The pull-back of differentials respects the torus.** -/
theorem tangentFormAction_pullTangentForms (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hd' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f') (hg' : ∀ k, f (C.node k).1 = f (C.node k).2)
    {u : Fin 3 → ℂ} {ξ : atlas ℂ C.carrier → ℂ → ℂ} {ξ' : atlas ℂ C'.carrier → ℂ → ℂ}
    (hξ : IsTorusField C.node f u ξ) (hξ' : IsTorusField C'.node f' u ξ')
    (hH : tensorMap (-1) (biholHomeomorph H).toOpenPartialHomeomorph.symm ξ' = ξ)
    (θ : tangentForms C'.node f') :
    tangentFormAction hd hg' hξ (pullTangentForms hn hf' hf hg θ) =
      pullTangentForms hn hf' hf hg (tangentFormAction hd' hg hξ' θ) := by
  refine Subtype.ext (funext₂ fun σ i => funext₂ fun E z => ?_)
  by_cases hz : z ∈ E.1.target ∩ E.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ branches C.node)
  · have : Nonempty C.carrier := ⟨E.1.symm z⟩
    have ho : IsOpenEmbedding H.toEquiv := (biholHomeomorph H).isOpenEmbedding
    have hE : (biholHomeomorph H).toOpenPartialHomeomorph =
        ho.toOpenPartialHomeomorph H.toEquiv := by
      refine OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun x => ?_) (by simp)
      obtain ⟨y, rfl⟩ := H.toEquiv.surjective x
      exact ((biholHomeomorph H).symm_apply_apply y).trans
        (ho.toOpenPartialHomeomorph_left_inv _).symm
    rw [hE] at hH
    have hfin : (branches C'.node).Finite := (finite_range _).union (finite_range _)
    set x := H.toEquiv (E.1.symm z)
    set F : atlas ℂ C'.carrier := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    have hF : F.1.symm (F.1 x) = x := F.1.left_inv (mem_chart_source ℂ x)
    have hxU : x ∈ f' ⁻¹' (chart σ).source \ branches C'.node :=
      ⟨by rw [mem_preimage, hf]; exact hz.2.1, fun h => hz.2.2
        ((preimage_branches_of_image_eq hn).subset h)⟩
    have hxF : F.1 x ∈ F.1.target ∩ F.1.symm ⁻¹' (f' ⁻¹' (chart σ).source \ branches C'.node) :=
      ⟨F.1.map_source (mem_chart_source ℂ x), by rwa [mem_preimage, hF]⟩
    have h1 (η : atlas ℂ C'.carrier → ℂ → ℂ) : pullForm H.toEquiv η E z =
        η F (F.1 x) * deriv (F.1 ∘ H.toEquiv ∘ E.1.symm) z ^ (1 : ℤ) :=
      indicator_of_mem hz.1 _
    refine (tangentFormAction_apply hd hg' hξ (pullTangentForms hn hf' hf hg θ) i hz).trans
      (Eq.trans ?_ ((h1 _).trans (congrArg (· * _)
        (tangentFormAction_apply hd' hg hξ' θ i hxF))).symm)
    have h2 := tensorMap_lieDerivative (k := 1) (E := (ho.toOpenPartialHomeomorph H.toEquiv).symm)
      (H.mdifferentiable_toFun.mdifferentiableOn (s := univ)) hξ'.mem_vectorFields
      (f := E) ⟨hz.1, by simp⟩
      (.of_forall (isTensorAt_of_mem_formsOn (θ.2.1.1 σ i)))
      ((θ.2.1.1 σ i F F).1.differentiableAt ((F.1.isOpen_inter_preimage_symm
        ((isOpen_preimage_source hf' σ).sdiff hfin.isClosed)).mem_nhds hxF))
    rw [sub_mul, mul_assoc, ← h1, ← h1, coe_pullTangentForms,
      pullForm_eq_tensorMap ho, pullForm_eq_tensorMap ho, h2, hH]
  · exact (((tangentFormAction hd hg' hξ (pullTangentForms hn hf' hf hg θ)).2.1.1 σ i E E).2.1
      hz).trans (((pullTangentForms hn hf' hf hg (tangentFormAction hd' hg hξ' θ)).2.1.1
        σ i E E).2.1 hz).symm

end GromovWitten.ToricTriangulation
