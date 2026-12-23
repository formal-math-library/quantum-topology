/-
Lemmas only: the hat Floer homology groups of a grid diagram depend only on the link.
-/
import Canon.KnotFloer.HatHomology
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MinusHatInvariant

/-!
# The hat Floer homology groups of a grid diagram depend only on the link

The groups `KnotFloer.hatLinkHomology` and `KnotFloer.hatHomology` are read off a grid diagram,
with a sign assignment and one chosen column on each component.  Two grid diagrams of one link
are joined by grid moves that keep track of the components
(`Grid.Diagram.lMoveEquiv_of_presentsAt`), and the hat version of grid homology is carried
along every such move (`Grid.Diagram.isMoveInvariant_minusHatEquiv`,
`Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`); so the two diagrams give isomorphic groups, for
all sign assignments and all chosen columns.

* `KnotFloer.nonempty_hatLinkHomology_addEquiv_of_presentsAt`: the hat link Floer groups, the
  Alexander multi-grading being indexed by the components of the link.
* `KnotFloer.nonempty_hatHomology_addEquiv_of_presents`: the hat knot Floer groups.
-/

open scoped Manifold DirectSum

namespace KnotFloer

variable {l n n' : ℕ}

/-- The marked columns of a grid presentation can be moved, inside their components, to any
choice `u` of one column on each component. -/
theorem exists_presentsAt_image_eq
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {G : Grid.Diagram n} {start : Fin l → Fin n} (hG : G.PresentsAt start L)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) :
    ∃ start' : Fin l → Fin n, G.PresentsAt start' L ∧
      (∀ k, G.comp (start' k) = G.comp (start k)) ∧
      Finset.univ.image start' = Finset.univ.image u.1 := by
  have hb₀ := hG.bijective
  have hc : ∀ k, G.comp (u.1 (G.comp (start k))) = G.comp (start k) := fun k => u.2 _
  have hb : Function.Bijective (G.comp ∘ fun k => u.1 (G.comp (start k))) := by
    have : (G.comp ∘ fun k => u.1 (G.comp (start k))) = G.comp ∘ start := funext hc
    rw [this]
    exact hb₀
  obtain ⟨K₁, hK₁⟩ := G.exists_presentsAt hb
  refine ⟨_, hK₁.of_isotopic (hK₁.isotopic_of_comp_eq hG hc), hc, ?_⟩
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨k, hk⟩ := hb₀.surjective c
    exact ⟨k, by simp only [Function.comp_apply] at hk; rw [hk]⟩

/-- The hat link Floer homology groups depend only on the link: let `G` and `G'` be grid
presentations of one link `L` with `l` numbered components, `e` and `e'` the numberings of the
components of the two diagrams by those of `L`.  Then, for all sign assignments and all choices
of one column on each component, the groups of `G` and of `G'` in the same Maslov grading and
the same Alexander multi-grading `s`, indexed by the components of `L`, are isomorphic. -/
theorem nonempty_hatLinkHomology_addEquiv_of_presentsAt
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (G' : Grid.Diagram n') (start : Fin l → Fin n)
    (start' : Fin l → Fin n') (hG : G.PresentsAt start L) (hG' : G'.PresentsAt start' L)
    (e : G.Component ≃ Fin l) (he : ∀ k, e (G.comp (start k)) = k)
    (e' : G'.Component ≃ Fin l) (he' : ∀ k, e' (G'.comp (start' k)) = k)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℤ) (s : Fin l → ℚ) :
    Nonempty (hatLinkHomology G S u d (fun c => s (e c)) ≃+
      hatLinkHomology G' S' u' d (fun c => s (e' c))) := by
  obtain ⟨start₁, h₁, hc₁, himg⟩ := exists_presentsAt_image_eq hG u
  obtain ⟨start₁', h₁', hc₁', himg'⟩ := exists_presentsAt_image_eq hG' u'
  have hnext : ∀ {m : ℕ} (D : Grid.Diagram m) (c : Fin m), D.comp (D.next c) = D.comp c :=
    fun D c => Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)
  have hm₁ : ∀ k, e (G.comp (start₁ k)) = k := fun k => by rw [hc₁, he]
  have hm₁' : ∀ k, e' (G'.comp (start₁' k)) = k := fun k => by rw [hc₁', he']
  -- the two diagrams are joined by labelled grid moves, which carry the hat homology along
  have hmove := Grid.Diagram.lMoveEquiv_of_presentsAt L G G' start₁ start₁' h₁ h₁'
    (fun c => e (G.comp c)) (fun c => e' (G'.comp c))
    (fun c => by rw [hnext]) hm₁ (fun c => by rw [hnext]) hm₁'
  have hinv : G.MinusHatEquiv ℤ G' start₁ start₁' e e' S.sign S'.sign :=
    (Grid.Diagram.isMoveInvariant_minusHatEquiv ℤ).of_lMoveEquiv hmove e (fun _ => rfl) e'
      (fun _ => rfl) start₁ hm₁ start₁' hm₁' (S.isSignFunction ℤ) (S'.isSignFunction ℤ)
  obtain ⟨ψ⟩ := hinv.2 d s
  rw [himg, himg'] at ψ
  exact ⟨ψ⟩

/-- The hat knot Floer homology groups depend only on the link: two grid presentations of one
link give isomorphic groups in every Maslov grading and every Alexander grading, for all sign
assignments and all choices of one column on each component. -/
theorem nonempty_hatHomology_addEquiv_of_presents
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Grid.Diagram n) (G' : Grid.Diagram n') (hG : G.Presents L) (hG' : G'.Presents L)
    (S : Grid.SignAssignment n) (S' : Grid.SignAssignment n')
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : G'.Component → Fin n' // ∀ c, G'.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃+ hatHomology G' S' u' d i) := by
  obtain ⟨start, hstart⟩ := Grid.Diagram.presents_iff_exists_presentsAt.mp hG
  obtain ⟨start', hstart'⟩ := Grid.Diagram.presents_iff_exists_presentsAt.mp hG'
  have hb := hstart.bijective
  have hb' := hstart'.bijective
  obtain ⟨e, he⟩ : ∃ e : G.Component ≃ Fin l, ∀ k, e (G.comp (start k)) = k :=
    ⟨(Equiv.ofBijective _ hb).symm, fun k => (Equiv.ofBijective _ hb).symm_apply_apply k⟩
  obtain ⟨e', he'⟩ : ∃ e' : G'.Component ≃ Fin l, ∀ k, e' (G'.comp (start' k)) = k :=
    ⟨(Equiv.ofBijective _ hb').symm, fun k => (Equiv.ofBijective _ hb').symm_apply_apply k⟩
  have hcard : Fintype.card G.Component = Fintype.card G'.Component :=
    Fintype.card_congr (e.trans e'.symm)
  -- the bijection of the index sets of the two direct sums
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} ≃
      {p : ℤ × (G'.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G'.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      ∀ p, (Φ p).1.1 = p.1.1 ∧ (Φ p).1.2 = fun c => p.1.2 (e.symm (e' c)) :=
    ⟨{ toFun := fun p => ⟨(p.1.1, fun c => p.1.2 (e.symm (e' c))), by
          rw [← hcard]; exact p.2.1, (Equiv.sum_comp (e'.trans e.symm) p.1.2).trans p.2.2⟩
       invFun := fun p => ⟨(p.1.1, fun c => p.1.2 (e'.symm (e c))), by
          rw [hcard]; exact p.2.1, (Equiv.sum_comp (e.trans e'.symm) p.1.2).trans p.2.2⟩
       left_inv := fun p => by
         apply Subtype.ext
         apply Prod.ext
         · rfl
         · funext c
           simp
       right_inv := fun p => by
         apply Subtype.ext
         apply Prod.ext
         · rfl
         · funext c
           simp }, fun p => ⟨rfl, rfl⟩⟩
  have key : ∀ p : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
      Nonempty (hatLinkHomology G S u p.1.1 p.1.2 ≃+
        hatLinkHomology G' S' u' (Φ p).1.1 (Φ p).1.2) := by
    intro p
    rw [(hΦ p).1, (hΦ p).2]
    have h := nonempty_hatLinkHomology_addEquiv_of_presentsAt L G G' start start' hstart hstart'
      e he e' he' S S' u u' p.1.1 (fun k => p.1.2 (e.symm k))
    have hs : (fun c => p.1.2 (e.symm (e c))) = p.1.2 := funext fun c => by
      rw [Equiv.symm_apply_apply]
    rw [hs] at h
    exact h
  have e1 : (⨁ p : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
        hatLinkHomology G S u p.1.1 p.1.2) ≃+
      (⨁ p : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
        hatLinkHomology G' S' u' (Φ p).1.1 (Φ p).1.2) :=
    DFinsupp.mapRange.addEquiv fun p => (key p).some
  have e2 : (⨁ q : {p : ℤ × (G'.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G'.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
        hatLinkHomology G' S' u' q.1.1 q.1.2) ≃+
      (⨁ p : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)},
        hatLinkHomology G' S' u' (Φ p).1.1 (Φ p).1.2) :=
    DirectSum.equivCongrLeft Φ.symm
  exact ⟨e1.trans e2.symm⟩

end KnotFloer
