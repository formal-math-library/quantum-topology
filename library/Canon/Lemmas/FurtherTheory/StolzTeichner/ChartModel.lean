import Canon.Lemmas.FurtherTheory.StolzTeichner.ChartPositions

/-!
# The local form of charts

A chart with values in the super Euclidean plane that is an open embedding identifies its domain,
over a trivialised open set of parameters, with an open piece of the product of a superdomain with
the plane.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

variable {M S : CSManifold.{0}} {n q : ℕ} {D : Opens (EuclideanSpace ℝ (Fin n) × ℂ)}

theorem PlaneChart.IsOpenEmbedding.exists_model {p : Hom M S} {c : PlaneChart M}
    (hc : c.IsOpenEmbedding p) (t : S.Trivialization n q) :
    ∃ (D : Opens (EuclideanSpace ℝ (Fin n) × ℂ)) (hD : ∀ x ∈ D, x.1 ∈ t.image)
      (g : Hom (planeDomain q D) M),
      g.IsIsoOnto (c.domain ⊓ Opens.comap p.toContinuousMap t.domain) ∧
        p.comp g = t.ofDomain.comp (planeProj q hD) ∧
          c.coords.pullback g = (standardPoint q D).restrict le_top := by
  obtain ⟨O, hO, hcO, huniv⟩ := hc
  let D : Opens (EuclideanSpace ℝ (Fin n) × ℂ) :=
    ⟨(fun x : t.image × ℂ => (x.1.1, x.2)) '' {x | (t.ofDomain x.1, x.2) ∈ O},
      (t.image.isOpenEmbedding'.isOpenMap.prodMap IsOpenMap.id) _
        (hO.preimage ((t.ofDomain.toContinuousMap.continuous.comp continuous_fst).prodMk
          continuous_snd))⟩
  have hD : ∀ x ∈ D, x.1 ∈ t.image := by
    rintro _ ⟨x, -, rfl⟩
    exact x.1.2
  have hDO : ∀ x (hx : x ∈ D), (t.ofDomain ⟨x.1, hD x hx⟩, x.2) ∈ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  obtain ⟨g, ⟨hgc, hgp, hgz⟩, -⟩ := huniv (planeDomain q D) (t.ofDomain.comp (planeProj q hD))
    (standardPoint q D) fun x => ⟨_, hasValue_zCoord x, hDO _ x.2⟩
  refine ⟨D, hD, g, ⟨fun x => ⟨hgc x, ?_⟩, fun T f hf => ?_⟩, hgp, hgz⟩
  · change p (g x) ∈ t.domain
    rw [show p (g x) = t.ofDomain (planeProj q hD x) from congrArg (fun k : Hom _ _ => k x) hgp]
    exact t.isIsoOnto_ofDomain.1 _
  · obtain ⟨a, ha, ha'⟩ := t.isIsoOnto_ofDomain.2 T (p.comp f) fun s => (hf s).2
    have hfc : ∀ s, f s ∈ c.domain := fun s => (hf s).1
    have hm : ∀ s, ∃ w, T.HasValue ((c.coords.pullback f).restrict (top_le_comap hfc)).z s w ∧
        ((a s).1, w) ∈ D := fun s => by
      obtain ⟨w, hw, hwO⟩ := hcO (f s) (hfc s)
      refine ⟨w, (hw.pullback f).restrict _ trivial, (a s, w), ?_, rfl⟩
      rw [← show t.ofDomain (a s) = p (f s) from congrArg (fun k : Hom _ _ => k s) ha] at hwO
      exact hwO
    have hz := (pullback_eq_restrict_iff c.coords g hgc (standardPoint q D)).1 hgz
    have e : ∀ (b : Hom T (planeDomain q D)) x, (g.comp b).onOpen c.domain (fun s => hgc (b s)) x =
        b.onGlobal (g.onOpen c.domain hgc x) := fun b x => g.onOpen_comp c.domain hgc b x
    refine (existsUnique_congr fun b => ⟨?_, ?_⟩).1 (existsUnique_toPlane hD a _ hm)
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      obtain ⟨O', hO', h⟩ := huniv T (p.comp f) ((c.coords.pullback f).restrict (top_le_comap hfc))
        fun s => by
          obtain ⟨w, hw, hwO⟩ := hcO (f s) (hfc s)
          exact ⟨w, (hw.pullback f).restrict _ trivial, hwO⟩
      refine (h _ ⟨fun s => hgc (b s), ?_, ?_⟩).trans (h _ ⟨hfc, rfl, ?_⟩).symm
      · refine (congrArg (Hom.comp · b) hgp).trans (Eq.trans ?_ ha)
        exact congrArg t.ofDomain.comp h₁
      · refine (pullback_eq_restrict_iff c.coords (g.comp b) (fun s => hgc (b s)) _).2 ?_
        rw [e, e, e, hz.1, hz.2.1, hz.2.2]
        exact ⟨h₂, h₃, h₄⟩
      · exact (pullback_eq_restrict_iff c.coords f hfc _).2 ⟨rfl, rfl, rfl⟩
    · rintro rfl
      refine ⟨ha' _ ?_, ?_, ?_, ?_⟩
      · exact (congrArg (Hom.comp · b) hgp).symm
      · exact (congrArg b.onGlobal.toAlgHom hz.1).symm.trans (e b _).symm
      · exact (congrArg b.onGlobal.toAlgHom hz.2.1).symm.trans (e b _).symm
      · exact (congrArg b.onGlobal.toAlgHom hz.2.2).symm.trans (e b _).symm

end FurtherTheory

end
