import Canon.Bridge.Proofs.LinkHomology.Square
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# Values of official cochains on chains

The value of an official singular cochain modulo two on a singular chain of the library, and its
behaviour under maps, coboundaries and for relative cochains.
-/

noncomputable section

open AlgebraicTopology Canon

namespace Published3.Links.CellularClasses

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}

/-- The value of a singular cochain modulo two on a singular chain. -/
def value (φ : singularCochain X (ZMod 2) d) : singularChains X d →+ ZMod 2 :=
  evalChain (toOtherCochain φ)

/-- A difference of cochains has the difference of the values. -/
theorem value_sub (φ ψ : singularCochain X (ZMod 2) d) (c : singularChains X d) :
    value (φ - ψ) c = value φ c - value ψ c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := value (φ - ψ)) (g := value φ - value ψ)
    fun σ => by simp [value, evalChain_toChain, toOtherCochain]) c

/-- A relative cochain is zero on the chains of the subset. -/
theorem value_eq_zero {S : Set X} {φ : singularCochain X (ZMod 2) d}
    (hφ : φ ∈ relativeCochains (ZMod 2) X (ZMod 2) S d) {c : singularChains X d}
    (hc : c ∈ chainsWithin S d) : value φ c = 0 :=
  AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (value φ) (H := ⊥) (fun σ hσ => by
    rw [AddSubgroup.mem_bot, value, evalChain_toChain]
    exact mem_relativeCochains_iff_forall.1 hφ _ fun s => hσ ⟨s, rfl⟩) hc)

/-- The value of a cochain pulled back along a map. -/
theorem value_map (f : C(X, Y)) (φ : singularCochain Y (ZMod 2) d) (c : singularChains X d) :
    value (singularCochainMap (ZMod 2) (ZMod 2) d f φ) c = value φ (pushChain f d c) :=
  DFunLike.congr_fun (singularChains_addHom_ext (g := (value φ).comp (pushChain f d)) fun σ => by
    rw [AddMonoidHom.comp_apply, pushChain_toChain, value, value, evalChain_toChain,
      evalChain_toChain]
    rfl) c

/-- The value of a coboundary is the value on the boundary. -/
theorem value_coboundary (η : singularCochain X (ZMod 2) d) (c : singularChains X (d + 1)) :
    value (singularCoboundary (ZMod 2) X (ZMod 2) d η) c = value η (singularBoundary X d c) := by
  rw [value, value, ModTwoCochain.evalChain_singularBoundary, toOtherCochain_coboundary]

/-- The value of a coboundary into a given degree. -/
theorem value_coboundaryTo (η : singularCochain X (ZMod 2) (d - 1)) (c : singularChains X d) :
    value (singularCoboundaryTo (ZMod 2) X (ZMod 2) d η) c =
      value η ((singularChainComplex X).d d (d - 1) c) := by
  cases d with
  | zero =>
    have h := value_sub (0 : singularCochain X (ZMod 2) 0) 0 c
    rw [sub_self, sub_self] at h
    exact h.trans (by simp)
  | succ d => exact value_coboundary η c

variable {Z : Set X}

/-- The value of a cochain of a subset on a chain that a map sends to the subset. -/
def valueOn (f : C(Y, X)) (ω : singularCochain Z (ZMod 2) d) : singularChains Y d →+ ZMod 2 :=
  (value ω).comp ((chainRestriction Z d).comp (pushChain f d))

variable {f : C(Y, X)} {c : singularChains Y d}

/-- A relative cochain is zero on the chains that the map sends to the smaller subset. -/
theorem valueOn_eq_zero {S : Set X} {ω : singularCochain Z (ZMod 2) d}
    (hω : ω ∈ relativeCochains (ZMod 2) Z (ZMod 2) (Subtype.val ⁻¹' S) d)
    (hc : pushChain f d c ∈ chainsWithin S d) : valueOn f ω c = 0 :=
  value_eq_zero hω (chainRestriction_mem_preimage hc)

/-- The value of a restriction of a cochain. -/
theorem valueOn_inclusion {Z' : Set X} (h : Z' ⊆ Z) (ω : singularCochain Z (ZMod 2) d)
    (hc : pushChain f d c ∈ chainsWithin Z' d) :
    valueOn f (singularCochainMap (ZMod 2) (ZMod 2) d
      ⟨Set.inclusion h, continuous_inclusion h⟩ ω) c = valueOn f ω c := by
  refine (value_map _ _ _).trans (congrArg (value ω) ?_)
  refine (chainRestriction_pushChain Z _).symm.trans (congrArg (chainRestriction Z d) ?_)
  exact (pushChain_comp _ _ _).symm.trans (pushChain_chainRestriction hc)

/-- The value of a cochain of the whole space restricted to the subset. -/
theorem valueOn_val (u : singularCochain X (ZMod 2) d)
    (hc : pushChain f d c ∈ chainsWithin Z d) :
    valueOn f (singularCochainMap (ZMod 2) (ZMod 2) d
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)) u) c = value u (pushChain f d c) :=
  (value_map _ _ _).trans (congrArg (value u) (pushChain_chainRestriction hc))

/-- The value of a coboundary. -/
theorem valueOn_coboundaryTo (η : singularCochain Z (ZMod 2) (d - 1))
    (hc : pushChain f d c ∈ chainsWithin Z d) :
    valueOn f (singularCoboundaryTo (ZMod 2) Z (ZMod 2) d η) c =
      valueOn f η ((singularChainComplex Y).d d (d - 1) c) := by
  refine (value_coboundaryTo _ _).trans (congrArg (value η) ?_)
  cases d with
  | zero =>
    have h (W : Type) [TopologicalSpace W] : (singularChainComplex W).d 0 0 = 0 :=
      (singularChainComplex W).shape 0 0 (by simp)
    rw [Nat.zero_sub, h, h]
    exact (map_zero ((chainRestriction Z 0).comp (pushChain f 0))).symm
  | succ d =>
    refine (chainRestriction_pushChain Z _).symm.trans (congrArg (chainRestriction Z d) ?_)
    exact (pushChain_singularBoundary _ _).trans ((congrArg (singularBoundary X d)
      (pushChain_chainRestriction hc)).trans (pushChain_singularBoundary f c).symm)

/-- A homomorphism on the chains gives a relative cocycle of two subsets, if it is zero on the
chains of the smaller one and on the boundaries from the larger one. -/
theorem exists_relativeCocycle (e : Y ≃ₜ X) {S : Set X} {φ : singularChains Y d →+ ZMod 2}
    (h0 : ∀ c ∈ chainsWithin (e ⁻¹' S) d, φ c = 0)
    (h1 : ∀ c ∈ chainsWithin (e ⁻¹' Z) (d + 1), φ (singularBoundary Y d c) = 0) :
    ∃ ω : relativeCocycles (ZMod 2) Z (ZMod 2) (Subtype.val ⁻¹' S) d,
      ∀ c, pushChain ⟨e, e.continuous⟩ d c ∈ chainsWithin Z d →
        valueOn ⟨e, e.continuous⟩ ω.1 c = φ c := by
  let g : C(Z, Y) := ⟨fun z => e.symm z, by fun_prop⟩
  let ω := singularCochainMap (ZMod 2) (ZMod 2) d g (ofOtherCochain fun σ => φ σ.toChain)
  have hω (c : singularChains Z d) : value ω c = φ (pushChain g d c) := by
    refine (value_map _ _ _).trans ?_
    refine DFunLike.congr_fun (singularChains_addHom_ext fun σ => ?_) (pushChain g d c)
    rw [value, evalChain_toChain, toOtherCochain_ofOtherCochain]
  refine ⟨⟨ω, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩, fun c hc => ?_⟩
  · have h := hω (SingularSimplex.toChain ((TopCat.of Z).toSSetObjEquiv _ σ))
    rw [value, evalChain_toChain, toOtherCochain, Equiv.symm_apply_apply] at h
    exact h.trans (h0 _ (pushChain_mem_chainsWithin g (A := Subtype.val ⁻¹' S)
      (fun z hz => (congrArg (· ∈ S) (e.apply_symm_apply z)).mpr hz) (toChain_mem_chainsOf
        (Set.range_subset_iff.2 hσ))))
  · refine toOtherCochain_injective (funext fun σ => ?_)
    have h := value_coboundary ω σ.toChain
    rw [hω, pushChain_singularBoundary, h1, value, evalChain_toChain] at h
    · exact h
    · exact pushChain_mem g (fun z => (congrArg (· ∈ Z) (e.apply_symm_apply z)).mpr z.2) _
  · refine (hω _).trans (congrArg φ ?_)
    let s : C(X, Y) := ⟨e.symm, e.symm.continuous⟩
    let t : C(Y, X) := ⟨e, e.continuous⟩
    have hs : s.comp t = ContinuousMap.id Y := ContinuousMap.ext e.symm_apply_apply
    refine (pushChain_comp s (subtypeInclusion Z) _).trans ?_
    refine (congrArg (pushChain s d) (pushChain_chainRestriction hc)).trans ?_
    rw [← pushChain_comp, hs, pushChain_id]

end Published3.Links.CellularClasses
