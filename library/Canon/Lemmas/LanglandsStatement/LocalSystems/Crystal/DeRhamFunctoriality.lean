import Canon.Lemmas.ClassicalLanglands.Torsor.DescendedMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.DeRhamTorsor

/-!
# The torsor of a transport is natural in the point of the de Rham space

For a map of algebras `φ : T →ₐ[k] T'` the torsor of a transport at the image of a point of
`X_dR(T)` is, in exactly one way, the inverse image of the torsor at the point.

## Main results

* `DeRhamCrystal.existsUnique_mapOver_reducedMap`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry SieveDescent

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G X}
  {τ : Transport P.proj fun _ _ _ a b => IsClose a b}
  {T : Type u} [CommRing T] [Algebra k T]
  {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}

variable (τ z) in
/-- A family of maps exhibits `Q` as the torsor of the transport at `z`: the inverse images along
the lifts map to it compatibly with the transport. -/
def IsTorsorAt {Q : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    (e : ∀ {N : Over (Spec (CommRingCat.of k))}
      {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
        IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) Q) : Prop :=
  ∀ {N N' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
    {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))}
    {f' : N' ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} {a' : N' ⟶ X}
    (ha : IsLift z f a) (ha' : IsLift z f' a')
    (m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a')),
    g ≫ f' = f → IsTransportMap τ m → m.hom ≫ (e ha').hom = (e ha).hom

variable {T' : Type u} [CommRing T'] [Algebra k T'] {φ : T →ₐ[k] T'}
  {z' : (Spec (.of (T' ⧸ nilradical T'))).asOver (Spec (.of k)) ⟶ X}

/-- A lift of the image of a point is a lift of the point. -/
theorem IsLift.comp_map (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
    {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T')).asOver (Spec (.of k))}
    {a : N ⟶ X} (ha : IsLift z' f a) : IsLift z (f ≫ algHomEquivSpec φ) a := by
  intro T'' _ _ w ψ hw
  obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective (w ≫ f)
  have hψ : ψ = χ.comp φ := algHomEquivSpec.injective
    (by rw [← hw, ← Category.assoc, ← hχ, algHomEquivSpec_comp])
  rw [ha T'' w χ hχ.symm, hz, hψ, reducedMap_comp, algHomEquivSpec_comp_assoc]

/-- **The torsors of a transport are natural**: there is exactly one map over `Spec φ` from the
torsor at the image of a point to that at the point that commutes with the maps from the inverse
images along lifts. -/
theorem existsUnique_mapOver_reducedMap [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom]
    [IsAffineHom G.hom] (hτ : τ.IsEquivariant) (hz : z' = algHomEquivSpec (reducedMap φ) ≫ z)
    {Q : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    {e : ∀ {N : Over (Spec (CommRingCat.of k))}
      {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
        IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) Q} (he : IsTorsorAt τ z @e)
    {Q' : SchemeTorsor G ((Spec (.of T')).asOver (Spec (.of k)))}
    {e' : ∀ {N : Over (Spec (CommRingCat.of k))}
      {f : N ⟶ (Spec (.of T')).asOver (Spec (.of k))} {a : N ⟶ X},
        IsLift z' f a → SchemeTorsor.MapOver f (P.pullback a) Q'} (he' : IsTorsorAt τ z' @e') :
    ∃! n : SchemeTorsor.MapOver (algHomEquivSpec φ) Q' Q,
      ∀ {N : Over (Spec (CommRingCat.of k))} {f : N ⟶ (Spec (.of T')).asOver (Spec (.of k))}
        {a : N ⟶ X} (ha : IsLift z' f a),
          (e' ha).hom ≫ n.hom = (e (ha.comp_map hz)).hom := by
  let Y : Over (Spec (CommRingCat.of k)) := (Spec (.of T')).asOver (Spec (.of k))
  let R : Sieve Y.left := liftSieve z'
  choose lift hlift using fun i : R.arrows.category =>
    (show ∃ a : member i ⟶ X, IsLift z' (memberι i) a from i.property)
  have hR := liftSieve_mem z'
  obtain ⟨n, hn, huniq⟩ := SchemeTorsor.existsUnique_mapOver_of_members hR
    (P := fun i => P.pullback (lift i)) (fun i => e' (hlift i)) (algHomEquivSpec φ)
    (fun i => e ((hlift i).comp_map hz)) fun {i j} a ν hν => by
      obtain ⟨μ, hμ⟩ := exists_mapOver_close hτ (memberMap a) (lift i) (lift j)
        (fun _ _ _ w => (hlift i).isClose (hlift j) (memberMap_memberι a) w)
      have hμν : ν.hom = μ.hom := congrArg SchemeTorsor.MapOver.hom
        ((e' (hlift j)).hom_ext_of_comp (hν.trans (he' (hlift i) (hlift j) μ
          (memberMap_memberι a) hμ).symm))
      rw [hμν]
      exact he _ _ μ (by rw [← Category.assoc, memberMap_memberι]) hμ
  refine ⟨n, fun {N f a} ha => ?_, fun n' hn' => huniq n' fun i => hn' (hlift i)⟩
  let i : R.arrows.category := ⟨Over.mk f.left, ha.mem_liftSieve⟩
  let g : N ⟶ member i := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))
  have hg : g ≫ memberι i = f := Over.OverMorphism.ext (Category.id_comp _)
  obtain ⟨μ, hμ⟩ := exists_mapOver_close hτ g a (lift i)
    (fun _ _ _ w => ha.isClose (hlift i) hg w)
  rw [← he' ha (hlift i) μ hg hμ, Category.assoc, hn i]
  exact he _ _ μ (by rw [← Category.assoc, hg]) hμ

end DeRhamCrystal
