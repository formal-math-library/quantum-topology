import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.DeRhamFunctoriality
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.TorsorTransport

/-!
# Maps of torsors with connection at the points of the de Rham space

A map of torsors with connection gives at each point of `X_dR` exactly one map of the torsors of
the two transports that agrees with it along the lifts of the point.

## Main results

* `DeRhamCrystal.existsUnique_hom_reducedPoint`;
* `DeRhamCrystal.commutesWithTransport_hom`: maps of torsors with connection commute with the
  transports.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry SieveDescent

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X : Over (Spec (CommRingCat.of k))} {P Q : SchemeTorsor G X}
  {τ : Transport P.proj fun _ _ _ a b => IsClose a b}
  {τ' : Transport Q.proj fun _ _ _ a b => IsClose a b}

/-- A map of torsors commutes with two transports. -/
def CommutesWithTransport (τ : Transport P.proj fun _ _ _ a b => IsClose a b)
    (τ' : Transport Q.proj fun _ _ _ a b => IsClose a b) (φ : P ⟶ Q) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (b) (h : IsClose (p ≫ P.proj) b) (h'),
    τ'.map (p ≫ φ.hom) b h' = τ.map p b h ≫ φ.hom

/-- Such a map commutes with the maps of inverse images of the transports. -/
theorem CommutesWithTransport.pullbackMap_hom {φ : P ⟶ Q}
    (hφ : CommutesWithTransport τ τ' φ) {N N' : Over (Spec (CommRingCat.of k))} {g : N ⟶ N'}
    {a : N ⟶ X} {a' : N' ⟶ X} (h : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ N), IsClose (w ≫ a) (w ≫ g ≫ a'))
    {m : SchemeTorsor.MapOver g (P.pullback a) (P.pullback a')} (hm : IsTransportMap τ m)
    {m' : SchemeTorsor.MapOver g (Q.pullback a) (Q.pullback a')} (hm' : IsTransportMap τ' m') :
    (SchemeTorsor.pullbackMap a φ).hom ≫ m'.hom =
      m.hom ≫ (SchemeTorsor.pullbackMap a' φ).hom := by
  refine (Q.isPullback_pullbackFst a').hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, SchemeTorsor.pullbackMap_fst]
    refine hom_ext_affinePoints fun T _ _ w => ?_
    have hp : IsClose ((w ≫ P.pullbackFst a) ≫ P.proj) (w ≫ (P.pullback a).proj ≫ g ≫ a') := by
      rw [Category.assoc, SchemeTorsor.pullbackFst_proj, ← Category.assoc, ← Category.assoc w]
      exact h T _
    have hfst : (w ≫ (SchemeTorsor.pullbackMap a φ).hom) ≫ Q.pullbackFst a =
        (w ≫ P.pullbackFst a) ≫ φ.hom := by
      rw [Category.assoc, SchemeTorsor.pullbackMap_fst, Category.assoc]
    have hproj : (w ≫ (SchemeTorsor.pullbackMap a φ).hom) ≫ (Q.pullback a).proj ≫ g ≫ a' =
        w ≫ (P.pullback a).proj ≫ g ≫ a' := by
      rw [Category.assoc, SchemeTorsor.Hom.hom_proj_assoc]
    have hq : IsClose (((w ≫ (SchemeTorsor.pullbackMap a φ).hom) ≫ Q.pullbackFst a) ≫ Q.proj)
        ((w ≫ (SchemeTorsor.pullbackMap a φ).hom) ≫ (Q.pullback a).proj ≫ g ≫ a') := by
      rw [hfst, hproj, Category.assoc, SchemeTorsor.Hom.hom_proj]
      exact hp
    calc w ≫ (SchemeTorsor.pullbackMap a φ).hom ≫ m'.hom ≫ Q.pullbackFst a'
        = τ'.map _ _ hq := (Category.assoc _ _ _).symm.trans (hm' T _ hq)
      _ = τ'.map ((w ≫ P.pullbackFst a) ≫ φ.hom) (w ≫ (P.pullback a).proj ≫ g ≫ a')
            (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj]; exact hp) :=
          τ'.map_congr hfst hproj
      _ = τ.map (w ≫ P.pullbackFst a) _ hp ≫ φ.hom := hφ T _ _ hp _
      _ = w ≫ m.hom ≫ P.pullbackFst a' ≫ φ.hom := by
          rw [← hm T w hp]
          simp only [Category.assoc]
  · rw [Category.assoc, m'.isPullback.w, SchemeTorsor.Hom.hom_proj_assoc, Category.assoc,
      SchemeTorsor.Hom.hom_proj, m.isPullback.w]

variable {T : Type u} [CommRing T] [Algebra k T]
  {z : (Spec (.of (T ⧸ nilradical T))).asOver (Spec (.of k)) ⟶ X}

/-- **A map that commutes with the transports gives one of the torsors at each point**: the only
one that agrees with it along the lifts. -/
theorem existsUnique_hom_reducedPoint [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom]
    [IsAffineHom G.hom] (hτ : τ.IsEquivariant) (hτ' : τ'.IsEquivariant) {φ : P ⟶ Q}
    (hφ : CommutesWithTransport τ τ' φ)
    {U : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    {e : ∀ {N : Over (Spec (CommRingCat.of k))}
      {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
        IsLift z f a → SchemeTorsor.MapOver f (P.pullback a) U} (he : IsTorsorAt τ z @e)
    {V : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    {e' : ∀ {N : Over (Spec (CommRingCat.of k))}
      {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X},
        IsLift z f a → SchemeTorsor.MapOver f (Q.pullback a) V} (he' : IsTorsorAt τ' z @e') :
    ∃! n : U ⟶ V, ∀ {N : Over (Spec (CommRingCat.of k))}
        {f : N ⟶ (Spec (.of T)).asOver (Spec (.of k))} {a : N ⟶ X} (ha : IsLift z f a),
          (e ha).hom ≫ n.hom = (SchemeTorsor.pullbackMap a φ).hom ≫ (e' ha).hom := by
  let Y : Over (Spec (CommRingCat.of k)) := (Spec (.of T)).asOver (Spec (.of k))
  let R : Sieve Y.left := liftSieve z
  choose lift₀ hlift using fun i : R.arrows.category =>
    (show ∃ a : member i ⟶ X, IsLift z (memberι i) a from i.property)
  let m (i : R.arrows.category) :
      SchemeTorsor.MapOver (memberι i ≫ 𝟙 Y) (P.pullback (lift₀ i)) V :=
    { hom := (SchemeTorsor.pullbackMap (lift₀ i) φ).hom ≫ (e' (hlift i)).hom
      isPullback := by
        rw [Category.comp_id]
        exact SchemeTorsor.isPullback_of_equivariant _
          (by rw [Category.assoc, (e' (hlift i)).isPullback.w, SchemeTorsor.Hom.hom_proj_assoc])
          (by
            rw [reassoc_of% (SchemeTorsor.pullbackMap (lift₀ i) φ).act_hom,
              (e' (hlift i)).act_hom, comp_lift_assoc]
            simp)
      act_hom := by
        rw [reassoc_of% (SchemeTorsor.pullbackMap (lift₀ i) φ).act_hom, (e' (hlift i)).act_hom,
          comp_lift_assoc]
        simp }
  obtain ⟨n, hn, huniq⟩ := SchemeTorsor.existsUnique_mapOver_of_members (liftSieve_mem z)
    (P := fun i => P.pullback (lift₀ i)) (fun i => e (hlift i)) (𝟙 Y) m fun {i j} a ν hν => by
      have hc : ∀ (T' : Type u) [CommRing T'] [Algebra k T']
          (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ member i),
          IsClose (w ≫ lift₀ i) (w ≫ memberMap a ≫ lift₀ j) := fun _ _ _ w =>
        (hlift i).isClose (hlift j) (memberMap_memberι a) w
      obtain ⟨μ, hμ⟩ := exists_mapOver_close hτ (memberMap a) (lift₀ i) (lift₀ j) hc
      obtain ⟨μ', hμ'⟩ := exists_mapOver_close hτ' (memberMap a) (lift₀ i) (lift₀ j) hc
      have hμν : ν.hom = μ.hom := congrArg SchemeTorsor.MapOver.hom
        ((e (hlift j)).hom_ext_of_comp (hν.trans (he (hlift i) (hlift j) μ
          (memberMap_memberι a) hμ).symm))
      change ν.hom ≫ _ ≫ _ = _ ≫ _
      rw [hμν, ← reassoc_of% hφ.pullbackMap_hom hc hμ hμ',
        he' (hlift i) (hlift j) μ' (memberMap_memberι a) hμ']
  refine ⟨⟨n.hom, n.isPullback.w.trans (Category.comp_id _), n.act_hom⟩,
    fun {N f a} ha => ?_, fun n' hn' => SchemeTorsor.Hom.ext (congrArg SchemeTorsor.MapOver.hom
      (huniq ⟨n'.hom, SchemeTorsor.isPullback_of_equivariant _
        (n'.hom_proj.trans (Category.comp_id _).symm) n'.act_hom, n'.act_hom⟩
          fun i => hn' (hlift i)))⟩
  let i : R.arrows.category := ⟨Over.mk f.left, ha.mem_liftSieve⟩
  let g : N ⟶ member i := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w f))
  have hg : g ≫ memberι i = f := Over.OverMorphism.ext (Category.id_comp _)
  have hc : ∀ (T' : Type u) [CommRing T'] [Algebra k T']
      (w : (Spec (.of T')).asOver (Spec (.of k)) ⟶ N), IsClose (w ≫ a) (w ≫ g ≫ lift₀ i) :=
    fun _ _ _ w => ha.isClose (hlift i) hg w
  obtain ⟨μ, hμ⟩ := exists_mapOver_close hτ g a (lift₀ i) hc
  obtain ⟨μ', hμ'⟩ := exists_mapOver_close hτ' g a (lift₀ i) hc
  change (e ha).hom ≫ n.hom = _
  rw [← he ha (hlift i) μ hg hμ, Category.assoc, hn i]
  change μ.hom ≫ _ ≫ _ = _
  rw [← reassoc_of% hφ.pullbackMap_hom hc hμ hμ', he' ha (hlift i) μ' hg hμ']

/-- Maps of torsors with connection commute with the transports of their connections. -/
theorem commutesWithTransport_hom [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom]
    [IsAffineHom G.hom] [IsSeparated X.hom] {A B : TorsorWithConnection G X} (φ : A ⟶ B)
    {σ : Transport A.torsor.proj fun _ _ _ a b => IsClose a b}
    (hσ : σ.Extends A.connection.firstTransport)
    {σ' : Transport B.torsor.proj fun _ _ _ a b => IsClose a b}
    (hσ' : σ'.Extends B.connection.firstTransport) :
    CommutesWithTransport σ σ' φ.toTorsorHom :=
  fun _ _ _ p b h h' => TorsorWithConnection.map_hom φ hσ hσ' p b h h'

end DeRhamCrystal
