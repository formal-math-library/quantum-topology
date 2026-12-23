import Canon.CGP.StandardSphere
import Canon.Lemmas.Links2.Proofs.DecoratedSurface.Relabelling
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphereRelabelling

/-!
# Spheres with a row of points

The proofs decorate the sphere by a row of coloured ends: its points lie on a great circle through
the base point, at any places in the order of the row, and they are framed along this circle. The
official standard sphere of the same sequence of colours and signs has its points at the numbers
`1, …, n` of `S² = ℂ ∪ {∞}`, and they are framed across the real axis. A diffeomorphism of decorated
surfaces carries one sphere to the other.

## Main results

* `Published2.Links.RowSphere.exists_diffeo_sphere`: the sphere of a row is diffeomorphic to the
  standard sphere.
-/

open SharedLemmasB.DecoratedSurface CGP Set
open Canon (SphereRow)
open QuantumGroup.UnrolledSl2

noncomputable section

namespace Published2.Links.RowSphere

variable {r : ℕ} [r.AtLeastTwo] (R : SphereRow r)

/-- The degree of a point of the sphere of a row is the degree of its end. -/
theorem pointDegree_sphere (j : Fin R.ends.length) : pointDegree R.sphere j = R.degree j := by
  obtain ⟨γ, hγ⟩ := exists_isPointMeridian (S := R.sphere.surface)
    (finite_range fun i => (R.sphere.point i).proj) (mem_range_self j)
  rw [pointDegree_eq R.sphere j hγ]
  refine (congrArg _ (R.omega_meridian_eq j γ hγ)).trans ?_
  show (if (!(R.ends.get j).2) = true then (-1 : ℤ) else 1) • R.signedDegree j = _
  rw [SphereRow.signedDegree]
  cases (R.ends.get j).2 <;> simp

/-- A row is determined by its ends, their places and their degrees. -/
theorem sphereRow_ext {R R' : SphereRow r} (h : R.ends.length = R'.ends.length)
    (he : ∀ j, R.ends.get j = R'.ends.get (Fin.cast h j))
    (hp : ∀ j, R.place j = R'.place (Fin.cast h j))
    (hd : ∀ j, R.degree j = R'.degree (Fin.cast h j)) : R = R' := by
  obtain ⟨l, p, _, d, _, _⟩ := R
  obtain ⟨l', p', _, d', _, _⟩ := R'
  obtain rfl : l = l' := List.ext_get h fun n h₁ _ => he ⟨n, h₁⟩
  obtain rfl : p = p' := funext hp
  obtain rfl : d = d' := funext hd
  rfl

/-- The ends of a row, as a sequence of official weight modules with signs. -/
def officialEnds : List (WeightModuleB r × Bool) :=
  R.ends.map fun a => (Bridge.ofOtherObj a.1, a.2)

/-- **The sphere of a row** is, up to a diffeomorphism of decorated surfaces, the official standard
sphere of the colours and signs of its ends. -/
theorem exists_diffeo_sphere : ∃ S : CGP.DecoratedSurface r,
    DecoratedSurface.IsStandardSphere (officialEnds R) S ∧
      Nonempty (Published2.DecoratedSurface.Diffeo S (ofOther R.sphere)) := by
  have hl : (officialEnds R).length = R.ends.length := List.length_map _
  let U := officialEnds R
  let d (k : Fin U.length) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := R.degree (Fin.cast hl k)
  have hU (k : Fin U.length) : U[k] = (Bridge.ofOtherObj (R.ends.get (Fin.cast hl k)).1,
    (R.ends.get (Fin.cast hl k)).2) := List.getElem_map _
  have hd (k : Fin U.length) : WeightModuleB.hasDegree r (d k) U[k].1 := by
    rw [hU, ← Bridge.weightDegree_toOtherObj, Bridge.toOtherObj_ofOtherObj]
    exact R.weightDegree_degree _
  have h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0 := by
    rw [← R.sum_signedDegree]
    exact Fintype.sum_equiv (finCongr hl) _ _ fun k => by rw [hU]; rfl
  let S := DecoratedSurface.standardSphere U d hd h0
  let m := DecoratedSurface.IsStandardSphere.mark U d hd
  have hm : Function.Injective m := fun i j h =>
    Fin.ext (DecoratedSurface.IsStandardSphere.point_injective _ (congrArg MarkedPoint.pt h))
  let σ : Fin (Nat.card S.marks) ≃ Fin U.length :=
    S.markEquiv.trans (Equiv.ofInjective m hm).symm
  have hσ (i) : S.mark i = m (σ i) :=
    (congrArg Subtype.val ((Equiv.ofInjective m hm).apply_symm_apply (S.markEquiv i))).symm
  have hn : Nat.card S.marks = U.length := (Nat.card_congr (Equiv.ofInjective m hm).symm).trans
    (Nat.card_fin _)
  have : SimplyConnectedSpace S.toOther.surface.carrier :=
    Canon.simplyConnectedSpace_sphere (by simp)
  obtain ⟨R', h, L, hplace, hL⟩ := S.toOther.exists_relabelling_rowSphere
    (fun i => R.place (Fin.cast (hn.trans hl) i)) (R.strictMono_place.comp fun _ _ hab => hab)
    ((finCongr hn).trans σ.symm)
  have hmark (j : Fin R'.ends.length) :
      S.mark (((finCongr hn).trans σ.symm) (Fin.cast h j)) = m (Fin.cast hn (Fin.cast h j)) :=
    (hσ _).trans (congrArg m (σ.apply_symm_apply _))
  have hR : R' = R := by
    refine sphereRow_ext (h.trans (hn.trans hl)) (fun j => Prod.ext ?_ ?_) hplace fun j => ?_
    · have hc := L.colour_eq (((finCongr hn).trans σ.symm) (Fin.cast h j))
      rw [hL] at hc
      refine hc.trans ((congrArg (fun p => Bridge.toOtherObj (MarkedPoint.colour p))
        (hmark j)).trans ?_)
      exact (congrArg (fun p => Bridge.toOtherObj p.1) (hU _)).trans
        (Bridge.toOtherObj_ofOtherObj _)
    · have hs := L.sign_eq (((finCongr hn).trans σ.symm) (Fin.cast h j))
      rw [hL] at hs
      exact (Bool.not_inj hs).trans ((congrArg MarkedPoint.positive (hmark j)).trans
        (congrArg Prod.snd (hU _)))
    · rw [← pointDegree_sphere]
      conv_lhs => rw [← hL j]
      rw [DecoratedSurface.pointDegree_pointEquiv, pointDegree_toOther, hmark]
      rfl
  subst hR
  exact ⟨S, ⟨d, hd, h0, rfl⟩, ⟨ofOther_toOther S ▸ DecoratedSurface.toDiffeo L⟩⟩

end Published2.Links.RowSphere

end
