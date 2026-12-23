import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Identities of bundles over the simplex

## Main definitions

* `HigherFusion.Region.SimplexBundle.idChain`: the identities of a bundle, as a chain of
  isomorphisms.

## Main results

* `HigherFusion.Region.BundleChain.eq_idChain`: all chains of no isomorphisms are of this kind.
-/

open Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {m n : ℕ}

namespace SimplexBundle

variable (b : SimplexBundle P n) (q : ℕ)

/-- The points of a resolution are the points of the region that it is. -/
theorem mem_resolved {j : Fin (n + 1)} {x : (P.prod (cube j)).Space} (hx : x ∈ b.U j) :
    x ∈ (resolved (b.fibre j) (b.U j)).space :=
  ⟨(b.subset j x hx).1, hx⟩

/-- The identities of a bundle, as a chain of isomorphisms. -/
def idChain : BundleChain P q n where
  bundle _ := b
  iso _ _ j := (Map.id (resolved (b.fibre j) (b.U j))).ψ
  isoFrame _ _ j := (Map.id (resolved (b.fibre j) (b.U j))).frame
  isFramedMap _ _ j :=
    let R := resolved (b.fibre j) (b.U j)
    have h : R.space = b.U j := Set.inter_eq_right.2 fun x hx => (b.subset j x hx).1
    (congrArg (fun U => IsFramedMap R R U (Map.id R).ψ (Map.id R).frame) h).mp
      (Map.id R).isFramedMap
  refl _ _ _ hx := ⟨Map.id_ψ (b.mem_resolved hx), Map.id_frame (b.mem_resolved hx)⟩
  trans _ _ _ _ _ hx := by
    rw [Map.id_ψ (b.mem_resolved hx)]
    exact ⟨Map.id_ψ (b.mem_resolved hx), fun t => by
      rw [Map.id_frame (b.mem_resolved hx), mul_one]⟩
  link _ _ i j h x hx hi := by
    have hl := b.mem_resolved (b.toLower_mem h hx hi)
    rw [Map.id_ψ (b.mem_resolved hx), Map.id_ψ hl]
    exact ⟨rfl, fun t => by
      rw [Map.id_frame (b.mem_resolved hx), Map.id_frame hl, mul_one, one_mul]⟩

/-- The identities are the identity over the vertices. -/
theorem isRigid_idChain : (b.idChain q).IsRigid where
  fibre _ _ := rfl
  iso _ _ j x hx := by
    have h := b.mem_resolved (b.generic j (x.1, x.2, 1) hx fun _ => ⟨zero_lt_one, le_rfl⟩)
    exact ⟨Map.id_ψ h, Map.id_frame h⟩

/-- The identities are natural in the simplex. -/
theorem idChain_reindex (θ : Fin (m + 1) →o Fin (n + 1)) :
    (b.idChain q).reindex θ = (b.reindex θ).idChain q := by
  refine BundleChain.ext_of_mem rfl fun c d j x hx => ?_
  have h := (b.idChain q).reindexIso_of_mem θ c d hx
  have h₁ := b.mem_resolved hx.2
  have h₂ := (b.reindex θ).mem_resolved hx
  exact ⟨h.1.trans ((Map.id_ψ h₁).trans (Map.id_ψ h₂).symm),
    h.2.trans (funext fun t => (Map.id_frame h₁ t).trans (Map.id_frame h₂ t).symm)⟩

end SimplexBundle

/-- Chains of no isomorphisms consist of a bundle. -/
theorem BundleChain.eq_idChain (c : BundleChain P 0 n) : c = (c.bundle 0).idChain 0 := by
  have h0 : ∀ a : Fin (0 + 1), a = 0 := fun a => Fin.ext (Nat.lt_one_iff.1 a.2)
  refine ext_of_mem (funext fun a => congrArg c.bundle (h0 a)) fun a b j x hx => ?_
  rw [h0 a] at hx ⊢
  rw [h0 b]
  have h := c.refl 0 j x hx
  have h' := ((c.bundle 0).idChain 0).refl 0 j x hx
  exact ⟨h.1.trans h'.1.symm, funext fun t => (h.2 t).trans (h'.2 t).symm⟩

end HigherFusion.Region

end
