/-
The homology of the part of a space over a contractible open set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.PairHomology

/-!
# The homology of an open part of a space

Let `f` be a map to a contractible space `D` which is a homeomorphism over an open set, and let `U`
be a contractible open set that contains the rest of `D`.  Then the homology of the part over `U`
embeds into that of the whole space, by the sequence of Mayer and Vietoris.

## Main results

* `Canon.EdgeTwist.exists_boundary_eq_inter`: cycles in the intersection of two open sets.
* `Canon.EdgeTwist.pushHomology_preimage_injective`: the homology of the part over `U`.
-/

open Finsupp Set Topology

noncomputable section

namespace Canon.EdgeTwist

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}
  (θ : EdgeTwist X R) {U V : Set X}

/-- A cycle in two open sets which bounds in both bounds in their intersection, if the cycles of the
next degree of the space bound. -/
theorem exists_boundary_eq_inter (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hX : ∀ c, θ.boundary k c = 0 → ∃ w, θ.boundary (k + 1) w = c)
    {a b : TwistedChains X R (k + 1)} (ha : a ∈ twistedWithin R U (k + 1))
    (hb : b ∈ twistedWithin R V (k + 1)) (hab : θ.boundary k a = θ.boundary k b) :
    ∃ c ∈ twistedWithin R (U ∩ V) (k + 1), θ.boundary k c = θ.boundary k a := by
  obtain ⟨g, hg⟩ := hX (a - b) (by rw [map_sub, hab, sub_self])
  obtain ⟨p, hp, q, hq, w, -, hw⟩ := θ.exists_add_boundary_eq hU hV (c := g)
    (by rw [hUV, twistedWithin_univ]; trivial)
    (hg ▸ sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb))
  have h : a - θ.boundary (k + 1) p = b + θ.boundary (k + 1) q := by
    rw [← hw, map_add, map_add, boundary_boundary, add_zero] at hg
    rw [sub_eq_iff_eq_add, add_assoc, add_comm (θ.boundary (k + 1) q), hg, add_sub_cancel]
  refine ⟨a - θ.boundary (k + 1) p, ?_, by rw [map_sub, boundary_boundary, sub_zero]⟩
  rw [twistedWithin_inter]
  exact ⟨sub_mem ha (θ.boundary_mem_within hp), h ▸ add_mem hb (θ.boundary_mem_within hq)⟩

/-- The cycles in a contractible set bound there. -/
theorem exists_boundary_eq_of_contractibleSpace [ContractibleSpace U]
    {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedWithin R U (k + 1)) (h : θ.boundary k c = 0) :
    ∃ w ∈ twistedWithin R U (k + 2), θ.boundary (k + 1) w = c := by
  obtain ⟨c, rfl⟩ := exists_pushTwisted_eq hc
  obtain ⟨w, hw⟩ := (θ.comap (subtypeInclusion U)).exists_boundary_eq_of_nullhomotopic
    (id_nullhomotopic U) (c := c) (pushTwisted_subtype_injective U (by
      rw [map_zero, ← h]
      exact θ.boundary_pushTwisted _ _))
  refine ⟨pushTwisted R (subtypeInclusion U) (k + 2) w, pushTwisted_mem_within _ (A := univ)
    (fun x _ => x.2) (by rw [twistedWithin_univ]; trivial), ?_⟩
  rw [← θ.boundary_pushTwisted]
  exact congrArg _ (hw.trans (mapDomain_id (v := c)))

/-- **Cycles over an open part.**  Let `f : F → D` be a map to a contractible space which is a
homeomorphism over an open set `V`, and `U` a contractible open set with `U ∪ V = D`.  Then a cycle
over `U` that bounds in `F` bounds over `U`. -/
theorem exists_boundary_eq_preimage {F D : Type} [TopologicalSpace F] [TopologicalSpace D]
    [ContractibleSpace D] {f : C(F, D)} {U V : Set D} [ContractibleSpace U] (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) {s : C(V, F)} (hs : ∀ y, f (s y) = y)
    (hs' : ∀ x (hx : f x ∈ V), s ⟨f x, hx⟩ = x) {z : TwistedChains F R (k + 1)}
    (hz : z ∈ twistedWithin R (f ⁻¹' U) (k + 1)) {w : TwistedChains F R (k + 2)}
    (hw : (EdgeTwist.trivial F R).boundary (k + 1) w = z) :
    ∃ w ∈ twistedWithin R (f ⁻¹' U) (k + 2), (EdgeTwist.trivial F R).boundary (k + 1) w = z := by
  obtain ⟨a, ha, b, hb, v, -, hv⟩ := (EdgeTwist.trivial F R).exists_add_boundary_eq
    (hU.preimage f.continuous) (hV.preimage f.continuous) (c := w)
    (by rw [← preimage_union, hUV, preimage_univ, twistedWithin_univ]; trivial)
    (Submodule.mem_sup_left (hw ▸ hz))
  rw [← hv, map_add, map_add, boundary_boundary, add_zero] at hw
  have hbz : (EdgeTwist.trivial F R).boundary (k + 1) b =
      z - (EdgeTwist.trivial F R).boundary (k + 1) a := (sub_eq_of_eq_add' hw.symm).symm
  have hbU := hbz ▸ sub_mem hz ((EdgeTwist.trivial F R).boundary_mem_within ha)
  -- the cycle in the target
  obtain ⟨a', ha', hab⟩ := (EdgeTwist.trivial D R).exists_boundary_eq_of_contractibleSpace
    (pushTwisted_mem_within f (mapsTo_preimage f U) hbU) (by
      rw [← (EdgeTwist.trivial D R).boundary_pushTwisted f]
      exact (congrArg _ ((EdgeTwist.trivial F R).boundary_boundary b)).trans (map_zero _))
  obtain ⟨c, hc, hcb⟩ := (EdgeTwist.trivial D R).exists_boundary_eq_inter hU hV hUV (fun c hc => by
      obtain ⟨w, hw⟩ := (EdgeTwist.trivial D R).exists_boundary_eq_of_nullhomotopic
        (id_nullhomotopic D) hc
      exact ⟨w, hw.trans (mapDomain_id (v := c))⟩) ha'
    (pushTwisted_mem_within f (mapsTo_preimage f V) hb)
    (hab.trans ((EdgeTwist.trivial D R).boundary_pushTwisted f b))
  -- the cycle in the source
  rw [twistedWithin_inter] at hc
  obtain ⟨c, rfl⟩ := exists_pushTwisted_eq hc.2
  obtain ⟨b, rfl⟩ := exists_pushTwisted_eq hb
  have hcV : (EdgeTwist.trivial V R).boundary (k + 1) c =
      pushTwisted R (f.restrictPreimage V) (k + 1) ((EdgeTwist.trivial _ R).boundary (k + 1) b) :=
    pushTwisted_subtype_injective V <| by
      refine ((EdgeTwist.trivial D R).boundary_pushTwisted (subtypeInclusion V) c).trans
        (hcb.trans (hab.trans ?_))
      rw [← (EdgeTwist.trivial F R).boundary_pushTwisted (subtypeInclusion (f ⁻¹' V))]
      refine (mapDomain_comp (v := (EdgeTwist.trivial _ R).boundary (k + 1) b)).symm.trans ?_
      exact mapDomain_comp (v := (EdgeTwist.trivial _ R).boundary (k + 1) b)
        (f := fun σ => (f.restrictPreimage V).comp σ) (g := fun σ => (subtypeInclusion V).comp σ)
  refine ⟨a + pushTwisted R s (k + 2) c, add_mem ha
    (pushTwisted_mem_within s (A := Subtype.val ⁻¹' U)
      (fun y hy => (congrArg (· ∈ U) (hs y)).mpr hy)
      ((Published2.Links.LocalCoefficients.pushTwisted_mem_within_iff V U c).1 hc.1)), ?_⟩
  rw [map_add, ← hw]
  congr 1
  rw [← (EdgeTwist.trivial F R).boundary_pushTwisted s,
    ← (EdgeTwist.trivial F R).boundary_pushTwisted (subtypeInclusion (f ⁻¹' V))]
  refine (congrArg _ hcV).trans (mapDomain_comp.symm.trans ?_)
  exact congrArg (fun g => mapDomain g _) (funext fun σ => ContinuousMap.ext fun t => hs' _ _)

/-- **The homology of an open part.**  Let `f : F → D` be a map to a contractible space which is a
homeomorphism over an open set `V`, and `U` a contractible open set with `U ∪ V = D`.  Then the
homology of the part over `U` in positive degrees embeds into that of `F`. -/
theorem pushHomology_preimage_injective {F D : Type} [TopologicalSpace F] [TopologicalSpace D]
    [ContractibleSpace D] {f : C(F, D)} {U V : Set D} [ContractibleSpace U] (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) {s : C(V, F)} (hs : ∀ y, f (s y) = y)
    (hs' : ∀ x (hx : f x ∈ V), s ⟨f x, hx⟩ = x) : Function.Injective
      (pushHomology (EdgeTwist.trivial F R) (subtypeInclusion (f ⁻¹' U)) (k + 1)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨z, rfl⟩ := relClass_surjective x
  obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 hx
  obtain ⟨w, hwU, hw⟩ := exists_boundary_eq_preimage hU hV hUV hs hs'
    (pushTwisted_mem_within (subtypeInclusion (f ⁻¹' U)) (A := univ) (fun x _ => x.2)
      (twistedWithin_univ (R := R).ge trivial)) (sub_eq_zero.1 ((Submodule.mem_bot R).1 hw)).symm
  obtain ⟨w, rfl⟩ := exists_pushTwisted_eq hwU
  refine relClass_eq_zero.2 ⟨w, twistedWithin_univ (R := R).ge trivial, ?_⟩
  refine (Submodule.mem_bot R).2 (sub_eq_zero.2 (pushTwisted_subtype_injective _ ?_))
  exact hw.symm.trans ((EdgeTwist.trivial F R).boundary_pushTwisted _ w).symm

end Canon.EdgeTwist
