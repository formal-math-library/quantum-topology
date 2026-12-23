import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.SeedQuiver

/-!
# The exchange matrix on all vertices of an `m`-triangulation: two versions that agree

Proofs in the library sum the arrows inside the faces of glued triangles
(`GarsideBaxter.DonaldsonThomas.vertexExchange`).  For the gluing of an ideal triangulation the
result is the official exchange matrix of its seed (`GarsideBaxter.seedExchange`), frozen vertices
included.
-/

namespace Published3.Links.SeedExchange

/-- The proof's exchange matrix on all vertices of the `m`-triangulation of an ideal triangulation
is the official exchange matrix of the seed: both index the entries by the classes of the vertices
of the faces. -/
theorem vertexExchange_eq_seedExchange {S F E : Type*} [TopologicalSpace S] [Fintype F]
    (T : Surface.IdealTriangulation S F E) (m : ℕ) :
    GarsideBaxter.DonaldsonThomas.vertexExchange T.side m = GarsideBaxter.seedExchange T m :=
  (GarsideBaxter.DonaldsonThomas.seedExchange_eq_vertexExchange T).symm

end Published3.Links.SeedExchange
